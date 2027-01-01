import AMDGPU.Lowering.Instr.Poll
import AMDGPU.Reconstruct.Frame
import AMDGPU.Reconstruct.PipelineRun
import AMDGPU.Reconstruct.PipelineWorkSpec

/-! Proofs of the statements in `PipelineWorkSpec`. -/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}

/-! ### Single steps -/

theorem Lays.fetch {code : List (Instr × Nat)} {pc : Nat} {instr : Instr} {size : Nat} (n : Nat) (laid : Lays program pc code)
    (h : code[n]? = some (instr, size)) : program (pc + ((code.take n).map (·.2)).sum) = some (instr, size) := by
  induction n generalizing code pc with
  | zero =>
    cases code with
    | nil => cases h
    | cons first code =>
      rw [List.getElem?_cons_zero] at h
      rw [Option.some.inj h] at laid
      exact laid.1
  | succ n ih =>
    cases code with
    | nil => cases h
    | cons first code =>
      rw [List.getElem?_cons_succ] at h
      have := ih laid.2 h
      rwa [List.take_succ_cons, List.map_cons, List.sum_cons, ← Nat.add_assoc]

theorem Lays.tail : ∀ {first rest : List (Instr × Nat)} {pc : Nat}, Lays program pc (first ++ rest) →
    Lays program (pc + (first.map (·.2)).sum) rest
  | [], _, _, laid => laid
  | (_, _) :: _, _, _, laid => by
    have := Lays.tail laid.2
    rwa [List.map_cons, List.sum_cons, ← Nat.add_assoc]

/-- What an instruction makes of a wave. -/
def after (program : Program) (w : Wave) : Wave :=
  match program w.pc with
  | some (instr, size) => match instr.effect w.regs (w.pc + size) with
    | .regs writes pc => { w with regs := w.regs.setAll writes, pc := pc }
    | .memory queue op => { w.enqueue queue op with pc := w.pc + size }
    | .wait _ _ => { w with pc := w.pc + size }
    | .barrier => { w with pc := w.pc + size, status := .barrier }
    | .exit => { w with status := .done }
    | _ => w
  | none => w

theorem issue_after {w w' : Wave} (issue : Machine.Issue program w w') : w' = after program w := by
  cases issue with
  | regs _ fetch effect | memory _ fetch effect | barrier _ fetch effect => simp only [after, fetch, effect]
  | wait _ fetch effect _ | exit _ fetch effect _ => simp only [after, fetch, effect]

/-- An instruction that only changes registers. -/
theorem step_regs {w : Wave} {instr : Instr} {size pc : Nat} {writes : List RegWrite} (running : w.status = .running)
    (fetch : program w.pc = some (instr, size)) (effect : instr.effect w.regs (w.pc + size) = .regs writes pc) :
    Machine.Issue program w { w with regs := w.regs.setAll writes, pc := pc } := .regs running fetch effect

/-! ### Registers -/

theorem exec_keeps {r r' : Regs} {vregs sregs : List Nat} (keeps : Keeps r r' vregs sregs) (apart : ∀ s ∈ sregs, s < 126) :
    r'.exec = r.exec := by
  have low := keeps.2 execReg fun member => absurd (apart _ member) (by decide)
  have high := keeps.2 (execReg + 1) fun member => absurd (apart _ member) (by decide)
  simp only [Regs.exec, Regs.pair, low, high]

theorem set_s (r : Regs) (dst : Nat) (value : Word) :
    (r.setAll [.s dst value]).sgpr dst = value ∧ Keeps r (r.setAll [.s dst value]) [] [dst] ∧ (r.setAll [.s dst value]).scc = r.scc :=
  ⟨Function.update_self .., ⟨fun _ _ => rfl, fun _ other => Function.update_of_ne (by simpa using other) _ _⟩, rfl⟩

theorem set_scc (r : Regs) (value : Bool) : (r.setAll [.scc value]).scc = value ∧ Keeps r (r.setAll [.scc value]) [] [] :=
  ⟨rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- The one active lane. -/
def Alone (lane : Fin 64) (r : Regs) : Prop := ∀ other : Fin 64, r.exec[other] = decide (other = lane)

theorem Alone.keeps {lane : Fin 64} {r r' : Regs} {vregs sregs : List Nat} (alone : Alone lane r) (keeps : Keeps r r' vregs sregs)
    (apart : ∀ s ∈ sregs, s < 126) : Alone lane r' := by unfold Alone; rw [exec_keeps keeps apart]; exact alone

theorem mov_effect {r : Regs} {lane : Fin 64} (alone : Alone lane r) (dst next : Nat) (value : Word) :
    ∃ writes, (Instr.vop1 .mov dst (.scalar (.lit value))).effect r next = .regs writes next ∧
      ((r.setAll writes).vgpr dst)[lane] = value ∧ Keeps r (r.setAll writes) [dst] [] := by
  refine ⟨_, rfl, ?_, fun index other => Function.update_of_ne (by simpa using other) _ _, fun _ _ => rfl⟩
  have on : r.exec[(lane : Nat)] = true := (alone lane).trans (decide_eq_true rfl)
  simp [Regs.setAll, Regs.set, mergeLanes, on, VOp1.eval, Regs.vsrc, Regs.ssrc]

/-- `v6` and `v7` hold the address of counter `o`. -/
structure Addressed (C : Counters Group) (o : Nat) (lane : Fin 64) (r : Regs) : Prop where
  low : (r.vgpr 6)[lane] = BitVec.ofNat 32 (C.place o)
  high : (r.vgpr 7)[lane] = BitVec.ofNat 32 (C.place o / 2 ^ 32)

theorem Addressed.keeps {C : Counters Group} {o : Nat} {lane : Fin 64} {r r' : Regs} {vregs sregs : List Nat} (h : Addressed C o lane r)
    (keeps : Keeps r r' vregs sregs) (low : 6 ∉ vregs) (high : 7 ∉ vregs) : Addressed C o lane r' :=
  ⟨(congrArg (·[lane]) (keeps.1 6 low)).trans h.low, (congrArg (·[lane]) (keeps.1 7 high)).trans h.high⟩

theorem Addressed.located {C : Counters Group} {o : Nat} {lane : Fin 64} {r : Regs} (h : Addressed C o lane r)
    (fits : C.place o < if (C.home o).isSome then 2 ^ 32 else 2 ^ 64) :
    ∃ location queue, r.locate (C.address o) = some location ∧ location.queue = some queue ∧ queue ≠ .flat ∧
      location.space = (if (C.home o).isSome then .lds else .global) ∧ (location.address 0)[lane] = some (C.place o) := by
  unfold Counters.address
  cases home : C.home o with
  | none =>
    simp only [home, Option.isSome_none, Bool.false_eq_true, ite_false] at fits ⊢
    obtain ⟨location, located, space, queue, address⟩ := located_place r 6 (C.place o) lane (by
      rw [show 6 + 1 = 7 from rfl, h.high, h.low, BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : C.place o / 2 ^ 32 < 2 ^ 32), ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)),
        Nat.shiftLeft_eq]
      omega)
    exact ⟨location, _, located, queue, by decide, space, address⟩
  | some g =>
    simp only [home, Option.isSome_some, ite_true] at fits ⊢
    obtain ⟨location, located, space, queue, address⟩ := lds_place r 6
    refine ⟨location, _, located, queue, by decide, space, ?_⟩
    rw [address, h.low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]

/-- The atomic operation of one lane. -/
theorem touch_effect {C : Counters Group} {o : Nat} {lane : Fin 64} {r : Regs} (alone : Alone lane r) (addressed : Addressed C o lane r)
    (fits : C.place o < if (C.home o).isSome then 2 ^ 32 else 2 ^ 64) (op : AtomicOp) (plain : op ≠ .cmpswap) :
    ∃ queue pending, queue ≠ .flat ∧ (∀ next, (Instr.atomic op (some 4) (C.address o) 2 0).effect r next = .memory queue pending) ∧
      pending.spills = [] ∧
      ∀ (waves : Nat) (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g pending result → (∀ h, C.home o = some h → h = g) →
        (C.home o = none → ∀ b < 4, m.Current g (C.place o + b)) →
        let m' := m.complete g i pending rest result
        C.memory m' o = (C.memory m o).write (C.place o) (op.eval ((C.memory m o).read (C.place o)) (r.vgpr 2)[lane] 0) ∧
          (∀ o', C.home o' ≠ C.home o → C.memory m' o' = C.memory m o') ∧
          ((m'.wave g i).regs.vgpr 4)[lane] = (C.memory m o).read (C.place o) ∧ Keeps rest.regs (m'.wave g i).regs [4] [] := by
  obtain ⟨location, queue, located, queued, line, space, address⟩ := addressed.located fits
  obtain ⟨pending, effect, -⟩ := atom_row_expected (Group := Group) (waves := 0) r (C.address o) location queue op (some 4) 2 0 0
    located queued
  have effect' : ∀ next, (Instr.atomic op (some 4) (C.address o) 2 0).effect r next = .memory queue pending := by
    intro next
    rw [← effect]
    simp only [Instr.effect]
  refine ⟨queue, pending, line, effect', Instr.atomic_calm effect, fun waves m g i rest result allowed own current => ?_⟩
  obtain ⟨pending', effect'', writes, lands⟩ := atom_row_settled (Group := Group) (waves := waves) r (C.address o) location queue op (some 4)
    2 0 0 located queued
  obtain rfl : pending' = pending := by
    have := effect''.symm.trans effect
    injection this
  obtain ⟨order, perm, memory, others, groups, values, keeps⟩ := lands m g i rest result allowed fun byte write => by
    obtain ⟨global, other, on, place, found, low, high⟩ := writes _ _ write
    rw [alone, decide_eq_true_eq] at on
    rw [on, address] at found
    cases found
    rw [← Nat.add_sub_cancel' low]
    refine current ?_ _ (by omega)
    rw [space] at global
    cases home : C.home o with
    | none => rfl
    | some h => rw [home] at global; cases global
  obtain rfl := one_turn r lane (location.address 0) _ alone address order perm
  have on : r.exec[lane] = true := by rw [alone, decide_eq_true rfl]
  have view (n : Machine Group waves) : C.memory n o = n.memory g location.space := by
    unfold Counters.memory
    rw [space]
    cases home : C.home o with
    | none => rfl
    | some h => rw [own h home]; rfl
  refine ⟨?_, fun o' differ => ?_, ?_, keeps⟩
  · rw [view, view]
    refine Eq.trans memory ?_
    simp only [List.foldl_cons, List.foldl_nil, atomTurn, address, plain, ite_false]
  · unfold Counters.memory
    cases home' : C.home o' with
    | none =>
      cases home : C.home o with
      | none => exact absurd (home'.trans home.symm) differ
      | some h => exact others .global (by rw [space, home]; simp)
    | some h' =>
      by_cases here : h' = g
      · subst here
        refine others .lds ?_
        rw [space]
        cases home : C.home o with
        | none => simp
        | some h => rw [home', home, own h home] at differ; exact absurd rfl differ
      · exact groups h' here
  · rw [values 4 rfl lane, on, address, view]
    simp only [ite_true, List.takeWhile_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, List.foldl_nil]

/-! ### Where a wave is -/

/-- The bit that shows the parity. -/
def bit (size : Nat) (x : Word) : Nat := if size ≤ x.toNat then 1 else 0

/-- What an operation has read, on its way to `SCC`. The offset is that of the next instruction. -/
def Reads (size : Nat) (x : Word) (lane : Fin 64) (r : Regs) : Nat → Prop
  | 8 | 9 => (r.vgpr 4)[lane] = x
  | 10 => r.sgpr 2 = x
  | 12 => r.scc = decide (size ≤ x.toNat)
  | _ => False

/-- The registers that stay: one lane, and the parity of the last arrival. -/
structure Base (lane : Fin 64) (t : Nat) (r : Regs) : Prop where
  alone : Alone lane r
  ticket : r.sgpr 0 = BitVec.ofNat 32 t
  parity : t < 2

/-- The operation and its operand. -/
def Act.op : Act → AtomicOp
  | .arrive _ _ => .inc
  | _ => .add
def Act.data (C : Counters Group) : Act → Word
  | .arrive o _ => phaseLimit (C.expected o)
  | _ => 0

/-- What the loop compares with. -/
def Act.against (t : Nat) : Act → Nat
  | .parity _ p => p % 2
  | _ => t

def Act.isArrive : Act → Bool
  | .arrive _ _ => true
  | _ => false

/-- An instruction with its size, and two numbers for its place: the bound on the steps to the next operation on a counter when
nothing is outstanding, and the same without the outstanding operations. -/
abbrev Entry := (Instr × Nat) × (Nat × Nat)

def Placed (program : Program) (rank : Nat → Nat × Nat) : Nat → List Entry → Prop
  | _, [] => True
  | pc, entry :: entries => program pc = some entry.1 ∧ rank pc = entry.2 ∧ Placed program rank (pc + entry.1.2) entries

/-- The words that the entries take. -/
def span (entries : List Entry) : Nat := (entries.map (·.1.2)).sum

theorem Placed.fetch {rank : Nat → Nat × Nat} {entries : List Entry} {pc : Nat} {entry : Entry} (n : Nat)
    (placed : Placed program rank pc entries) (h : entries[n]? = some entry) :
    program (pc + span (entries.take n)) = some entry.1 ∧ rank (pc + span (entries.take n)) = entry.2 := by
  induction n generalizing entries pc with
  | zero =>
    cases entries with
    | nil => cases h
    | cons first entries =>
      rw [List.getElem?_cons_zero] at h
      rw [Option.some.inj h] at placed
      exact ⟨placed.1, placed.2.1⟩
  | succ n ih =>
    cases entries with
    | nil => cases h
    | cons first entries =>
      rw [List.getElem?_cons_succ] at h
      have := ih placed.2.2 h
      rwa [List.take_succ_cons, span, List.map_cons, List.sum_cons, ← Nat.add_assoc]

theorem Placed.tail {rank : Nat → Nat × Nat} : ∀ {first rest : List Entry} {pc : Nat}, Placed program rank pc (first ++ rest) →
    Placed program rank (pc + span first) rest
  | [], _, _, placed => placed
  | _ :: _, _, _, placed => by
    have := Placed.tail placed.2.2
    rwa [span, List.map_cons, List.sum_cons, ← Nat.add_assoc]

theorem Placed.head {rank : Nat → Nat × Nat} : ∀ {first rest : List Entry} {pc : Nat}, Placed program rank pc (first ++ rest) →
    Placed program rank pc first
  | [], _, _, _ => trivial
  | _ :: _, _, _, placed => ⟨placed.1, placed.2.1, Placed.head placed.2.2⟩

/-- The entries of the work of a wave. Each instruction may add an operation, so it counts twice. -/
def mark (code : List (Instr × Nat)) : List Entry :=
  code.zipIdx.map fun entry => (entry.1, (5 + 2 * (code.length - entry.2), 5 + 2 * (code.length - entry.2)))

/-- Instruction `n` of an action. After the operation on the counter the rank is above that of the work that follows. -/
def actRank (follows n : Nat) : Nat := if n < 4 then 5 - n else 5 + 2 * follows + 11 - n

def Act.entries (C : Counters Group) (follows : Nat) (a : Act) : List Entry :=
  (a.code C).zipIdx.map fun entry => (entry.1, (actRank follows entry.2, 0))

def entries (C : Counters Group) (work : Nat → List (Instr × Nat)) : Nat → List Act → List Entry
  | k, [] => mark (work k) ++ [((.endpgm, 1), (1, 0))]
  | k, a :: acts => mark (work k) ++ (a.entries C (work (k + 1)).length ++ entries C work (k + 1) acts)

theorem map_zipIdx_fst {α β : Type} (f : Nat → β) (list : List α) (n : Nat) :
    ((list.zipIdx n).map fun entry => (entry.1, f entry.2)).map Prod.fst = list := by
  simp [Function.comp_def]

theorem entries_code (C : Counters Group) (work : Nat → List (Instr × Nat)) : ∀ (k : Nat) (acts : List Act),
    (entries C work k acts).map Prod.fst = workCode C work k acts
  | k, [] => by rw [entries, List.map_append, mark,
      map_zipIdx_fst (fun n => (5 + 2 * ((work k).length - n), 5 + 2 * ((work k).length - n)))]; rfl
  | k, a :: acts => by
    rw [entries, List.map_append, List.map_append, mark,
      map_zipIdx_fst (fun n => (5 + 2 * ((work k).length - n), 5 + 2 * ((work k).length - n))), Act.entries,
      map_zipIdx_fst (fun n => (actRank _ n, 0)), entries_code C work (k + 1) acts, workCode, List.append_assoc]

theorem mark_span (code : List (Instr × Nat)) (n : Nat) : span ((mark code).take n) = ((code.take n).map (·.2)).sum := by
  rw [span, List.map_take, mark]
  have : ((mark code).map fun entry => entry.1.2) = code.map (·.2) := by
    have := congrArg (List.map Prod.snd) (map_zipIdx_fst (fun n => (5 + 2 * (code.length - n), 5 + 2 * (code.length - n))) code 0)
    rw [List.map_map] at this
    exact this
  unfold mark at this
  rw [this, List.map_take]

theorem mark_get {code : List (Instr × Nat)} {n : Nat} {entry : Instr × Nat} (h : code[n]? = some entry) :
    (mark code)[n]? = some (entry, (5 + 2 * (code.length - n), 5 + 2 * (code.length - n))) := by
  simp [mark, List.getElem?_map, List.getElem?_zipIdx, h]

/-- The steps to the next operation on a counter or the end, at most. -/
def fuel (rank : Nat → Nat × Nat) (w : Wave) : Nat :=
  if w.status = .running then if w.outstanding = [] then (rank w.pc).1 else (rank w.pc).2 + w.outstanding.length else 0

variable {C : Counters Group} {prog : List Act} {rank : Nat → Nat × Nat} {work : Nat → List (Instr × Nat)}

theorem fuel_at {w : Wave} {n more : Nat} (idle : w.outstanding = []) (running : w.status = .running)
    (here : rank w.pc = (n, more)) : fuel rank w = n := by
  simp [fuel, idle, running, here]

theorem fuel_less {w w' : Wave} {n n' pc : Nat} (idle : w.outstanding = []) (running : w.status = .running)
    (at_ : rank w.pc = (n, 0)) (idle' : w'.outstanding = []) (running' : w'.status = .running) (here : w'.pc = pc)
    (at' : rank pc = (n', 0)) (less : n' < n) : fuel rank w' < fuel rank w := by
  subst here
  rw [fuel_at idle running at_, fuel_at idle' running' at']
  exact less

structure Fetches (program : Program) (rank : Nat → Nat × Nat) (C : Counters Group) (follows p : Nat) (a : Act) : Prop where
  low : program p = some (.vop1 .mov 6 (.scalar (.lit (BitVec.ofNat 32 (C.place a.counter)))), 2) ∧ rank p = (5, 0)
  high : program (p + 2) = some (.vop1 .mov 7 (.scalar (.lit (BitVec.ofNat 32 (C.place a.counter / 2 ^ 32)))), 2) ∧ rank (p + 2) = (4, 0)
  data : program (p + 4) = some (.vop1 .mov 2 (.scalar (.lit (a.data C))), 2) ∧ rank (p + 4) = (3, 0)
  atomic : program (p + 6) = some (.atomic a.op (some 4) (C.address a.counter) 2 0, 2) ∧ rank (p + 6) = (2, 0)
  wait : program (p + 8) = some (waitAll, 1) ∧ rank (p + 8) = (2 * follows + 12, 0)
  read : program (p + 9) = some (.readfirstlane 2 4, 1) ∧ rank (p + 9) = (2 * follows + 11, 0)
  compare : program (p + 10) = some (.scmp .geU32 (.reg 2) (.lit (BitVec.ofNat 32 (C.expected a.counter))), 2) ∧
    rank (p + 10) = (2 * follows + 10, 0)

/-- The first instructions are the same for all actions. -/
theorem code_touch (a : Act) : ∃ rest, a.code C = touch C a.counter a.op (a.data C) ++ rest := by
  cases a <;> exact ⟨_, rfl⟩

/-- Action `a`, which is action `k`, and all after it. -/
def actFrom (C : Counters Group) (work : Nat → List (Instr × Nat)) (prog : List Act) (k : Nat) (a : Act) : List Entry :=
  a.entries C (work (k + 1)).length ++ entries C work (k + 1) (prog.drop (k + 1))

theorem act_entry {a : Act} {k n : Nat} {entry : Instr × Nat} (h : (a.code C)[n]? = some entry) :
    (actFrom C work prog k a)[n]? = some (entry, (actRank (work (k + 1)).length n, 0)) := by
  have inside : n < (a.entries C (work (k + 1)).length).length := by
    rw [Act.entries, List.length_map, List.length_zipIdx]
    exact (List.getElem?_eq_some_iff.mp h).1
  rw [actFrom, List.getElem?_append_left inside]
  simp [Act.entries, List.getElem?_map, List.getElem?_zipIdx, h]

theorem act_offset (a : Act) (k n : Nat) (inside : n ≤ (a.code C).length) :
    span ((actFrom C work prog k a).take n) = (((a.code C).take n).map (·.2)).sum := by
  rw [actFrom, List.take_append_of_le_length (by rw [Act.entries, List.length_map, List.length_zipIdx]; exact inside), span, List.map_take]
  have := congrArg (List.map Prod.snd) (map_zipIdx_fst (fun n => (actRank (work (k + 1)).length n, 0)) (a.code C) 0)
  rw [List.map_map] at this
  rw [Act.entries, show (fun entry : Entry => entry.1.2) = Prod.snd ∘ Prod.fst from rfl, this, List.map_take]

theorem act_fetch {a : Act} {k n p : Nat} {entry : Instr × Nat} (laid : Placed program rank p (actFrom C work prog k a))
    (h : (a.code C)[n]? = some entry) {offset : Nat} (here : (((a.code C).take n).map (·.2)).sum = offset) :
    program (p + offset) = some entry ∧ rank (p + offset) = (actRank (work (k + 1)).length n, 0) := by
  have := laid.fetch n (act_entry h)
  rwa [act_offset a k n (Nat.le_of_lt (List.getElem?_eq_some_iff.mp h).1), here] at this

theorem touch_fetch {p k : Nat} {a : Act} (laid : Placed program rank p (actFrom C work prog k a)) :
    Fetches program rank C (work (k + 1)).length p a := by
  have get {n offset : Nat} {entry : Instr × Nat} {r : Nat} (h : (a.code C)[n]? = some entry)
      (here : (((a.code C).take n).map (·.2)).sum = offset) (value : actRank (work (k + 1)).length n = r) :
      program (p + offset) = some entry ∧ rank (p + offset) = (r, 0) := value ▸ act_fetch laid h here
  have big (n : Nat) (h : ¬n < 4) : actRank (work (k + 1)).length n = 5 + 2 * (work (k + 1)).length + 11 - n := ite_eq_right h
  cases a <;> exact ⟨get (n := 0) rfl rfl rfl, get (n := 1) rfl rfl rfl, get (n := 2) rfl rfl rfl, get (n := 3) rfl rfl rfl,
    get (n := 4) rfl rfl ((big 4 (by decide)).trans (by omega)), get (n := 5) rfl rfl ((big 5 (by decide)).trans (by omega)),
    get (n := 6) rfl rfl ((big 6 (by decide)).trans (by omega))⟩

theorem act_rest {p k offset : Nat} {a : Act} (laid : Placed program rank p (actFrom C work prog k a))
    (here : ((a.code C).map (·.2)).sum = offset) :
    Placed program rank (p + offset) (entries C work (k + 1) (prog.drop (k + 1))) := by
  have whole : span (a.entries C (work (k + 1)).length) = offset := by
    have := act_offset (C := C) (work := work) (prog := prog) a k (a.code C).length le_rfl
    rwa [List.take_length, here, actFrom,
      List.take_left' (by rw [Act.entries, List.length_map, List.length_zipIdx])] at this
  have := Placed.tail laid
  rwa [whole] at this

theorem arrive_fetch {p k : Nat} {a : Act} (laid : Placed program rank p (actFrom C work prog k a)) (kind : a.isArrive = true) :
    (program (p + 12) = some (.scselect32 0 (.lit 1) (.lit 0), 1) ∧ rank (p + 12) = (2 * (work (k + 1)).length + 9, 0)) ∧
      Placed program rank (p + 13) (entries C work (k + 1) (prog.drop (k + 1))) := by
  have big : actRank (work (k + 1)).length 7 = 2 * (work (k + 1)).length + 9 := (ite_eq_right (by decide)).trans (by omega)
  cases a with
  | arrive => exact ⟨big ▸ act_fetch laid (n := 7) rfl rfl, act_rest laid rfl⟩
  | _ => cases kind

theorem poll_fetch {p k : Nat} {a : Act} (laid : Placed program rank p (actFrom C work prog k a)) (kind : a.isArrive = false) :
    ∃ source, (program (p + 12) = some (.scselect32 1 (.lit 1) (.lit 0), 1) ∧ rank (p + 12) = (2 * (work (k + 1)).length + 9, 0)) ∧
      (program (p + 13) = some (.scmp .lgU32 (.reg 1) source, 1) ∧ rank (p + 13) = (2 * (work (k + 1)).length + 8, 0)) ∧
      (program (p + 14) = some (.cbranch .scc0 (-9), 1) ∧ rank (p + 14) = (2 * (work (k + 1)).length + 7, 0)) ∧
      Placed program rank (p + 15) (entries C work (k + 1) (prog.drop (k + 1))) ∧
      ∀ t (r : Regs), r.sgpr 0 = BitVec.ofNat 32 t → r.ssrc source = BitVec.ofNat 32 (a.against t) := by
  have seven : actRank (work (k + 1)).length 7 = 2 * (work (k + 1)).length + 9 := (ite_eq_right (by decide)).trans (by omega)
  have eight : actRank (work (k + 1)).length 8 = 2 * (work (k + 1)).length + 8 := (ite_eq_right (by decide)).trans (by omega)
  have nine : actRank (work (k + 1)).length 9 = 2 * (work (k + 1)).length + 7 := (ite_eq_right (by decide)).trans (by omega)
  cases a with
  | arrive => cases kind
  | parity o q => exact ⟨_, seven ▸ act_fetch laid (n := 7) rfl rfl, eight ▸ act_fetch laid (n := 8) rfl rfl,
      nine ▸ act_fetch laid (n := 9) rfl rfl, act_rest laid rfl, fun _ _ _ => rfl⟩
  | round o => exact ⟨_, seven ▸ act_fetch laid (n := 7) rfl rfl, eight ▸ act_fetch laid (n := 8) rfl rfl,
      nine ▸ act_fetch laid (n := 9) rfl rfl, act_rest laid rfl, fun _ r ticket => (show r.ssrc (.reg 0) = r.sgpr 0 from rfl).trans ticket⟩

/-- The wave is in the work before action `k`. `inside k t n` is the condition before instruction `n` of it. -/
def Working (C : Counters Group) (program : Program) (rank : Nat → Nat × Nat) (work : Nat → List (Instr × Nat))
    (inside : Nat → Nat → Nat → Wave → Prop) (prog : List Act) (k t : Nat) (w : Wave) : Prop :=
  ∃ n p, n < (work k).length ∧ k ≤ prog.length ∧ t < 2 ∧ Placed program rank p (entries C work k (prog.drop k)) ∧
    w.pc = p + (((work k).take n).map (·.2)).sum ∧ inside k t n w

inductive Stage (C : Counters Group) (program : Program) (rank : Nat → Nat × Nat) (work : Nat → List (Instr × Nat))
    (inside : Nat → Nat → Nat → Wave → Prop) (prog : List Act) (k t : Nat) (w : Wave) : Prop
  | working (within : Working C program rank work inside prog k t w)
  /-- Before the next action. -/
  | fresh (lane : Fin 64) (a : Act) (running : w.status = .running) (idle : w.outstanding = []) (act : prog[k]? = some a)
      (laid : Placed program rank w.pc (actFrom C work prog k a)) (base : Base lane t w.regs)
  | last (running : w.status = .running) (idle : w.outstanding = []) (all : prog.length ≤ k)
      (laid : program w.pc = some (.endpgm, 1) ∧ rank w.pc = (1, 0)) (between : Between t w) (parity : t < 2) (most : k ≤ prog.length)
  /-- The low half of the address is set, then the high half, then the operand. -/
  | set (lane : Fin 64) (p n : Nat) (a : Act) (running : w.status = .running) (idle : w.outstanding = []) (which : n = 1 ∨ n = 2 ∨ n = 3)
      (act : prog[k]? = some a) (laid : Placed program rank p (actFrom C work prog k a)) (pc : w.pc = p + 2 * n)
      (base : Base lane t w.regs) (low : (w.regs.vgpr 6)[lane] = BitVec.ofNat 32 (C.place a.counter))
      (high : 2 ≤ n → (w.regs.vgpr 7)[lane] = BitVec.ofNat 32 (C.place a.counter / 2 ^ 32))
      (data : n = 3 → (w.regs.vgpr 2)[lane] = a.data C)
  /-- The atomic operation is outstanding. -/
  | sent (lane : Fin 64) (p : Nat) (a : Act) (queue : Queue) (op : Pending) (running : w.status = .running)
      (act : prog[k]? = some a) (laid : Placed program rank p (actFrom C work prog k a)) (pc : w.pc = p + 8)
      (base : Base lane t w.regs) (place : Addressed C a.counter lane w.regs)
      (data : (w.regs.vgpr 2)[lane] = a.data C) (alone : w.outstanding = [op])
      (effect : ∀ next, (Instr.atomic a.op (some 4) (C.address a.counter) 2 0).effect w.regs next = .memory queue op)
  /-- An arrival is done, and its parity is on the way to `s0`. -/
  | arrived (lane : Fin 64) (p off before : Nat) (a : Act) (x : Word) (running : w.status = .running) (idle : w.outstanding = [])
      (next : k = before + 1) (kind : a.isArrive = true) (act : prog[before]? = some a)
      (laid : Placed program rank p (actFrom C work prog before a)) (pc : w.pc = p + off) (alone : Alone lane w.regs)
      (reads : Reads (C.expected a.counter) x lane w.regs off) (ticket : t = bit (C.expected a.counter) x)
  /-- The loop has read `x`. If that ends the wait, the wave is in its next stage already. -/
  | looked (lane : Fin 64) (p off here : Nat) (a : Act) (x : Word) (running : w.status = .running) (idle : w.outstanding = [])
      (kind : a.isArrive = false) (act : prog[here]? = some a) (laid : Placed program rank p (actFrom C work prog here a))
      (pc : w.pc = p + off) (base : Base lane t w.regs) (place : Addressed C a.counter lane w.regs)
      (data : (w.regs.vgpr 2)[lane] = a.data C)
      (reads : Reads (C.expected a.counter) x lane w.regs off ∨
        off = 13 ∧ w.regs.sgpr 1 = BitVec.ofNat 32 (bit (C.expected a.counter) x) ∨
        off = 14 ∧ w.regs.scc = decide (bit (C.expected a.counter) x ≠ a.against t))
      (next : k = if bit (C.expected a.counter) x ≠ a.against t then here + 1 else here)
  | ended (done : w.status = .done) (idle : w.outstanding = []) (all : prog.length ≤ k)

theorem bit_lt (size : Nat) (x : Word) : bit size x < 2 := by unfold bit; split <;> decide

theorem bit_word {size : Nat} {x : Word} (small : size < 2 ^ 32) :
    (SCmp.geU32.eval x (BitVec.ofNat 32 size)) = decide (size ≤ x.toNat) := by
  simp only [SCmp.eval, BitVec.ule, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

theorem compare_bits {a b : Nat} (ha : a < 2) (hb : b < 2) :
    SCmp.lgU32.eval (BitVec.ofNat 32 a) (BitVec.ofNat 32 b) = decide (a ≠ b) := by
  interval_cases a <;> interval_cases b <;> decide

theorem against_lt (a : Act) {t : Nat} (small : t < 2) : a.against t < 2 := by
  cases a with
  | parity o p => exact Nat.mod_lt _ (by decide)
  | _ => exact small

/-- A wave whose work is over stands before its next action or at the end. -/
theorem after_work {inside : Nat → Nat → Nat → Wave → Prop} {k t : Nat} {w : Wave} (most : k ≤ prog.length) (between : Between t w) (parity : t < 2)
    (laid : Placed program rank (w.pc - span (mark (work k))) (entries C work k (prog.drop k))) (here : span (mark (work k)) ≤ w.pc) :
    Stage C program rank work inside prog k t w ∧ fuel rank w ≤ 5 := by
  obtain ⟨lane, one⟩ := between.one
  cases act : prog[k]? with
  | none =>
    have all := List.getElem?_eq_none_iff.mp act
    rw [List.drop_eq_nil_of_le all, entries] at laid
    have tail := laid.tail
    rw [Nat.sub_add_cancel here] at tail
    exact ⟨.last between.running between.idle all ⟨tail.1, tail.2.1⟩ between parity most, by rw [fuel_at between.idle between.running tail.2.1]; decide⟩
  | some a =>
    obtain ⟨small, rfl⟩ := List.getElem?_eq_some_iff.mp act
    rw [List.drop_eq_getElem_cons small, entries] at laid
    have tail := laid.tail
    rw [Nat.sub_add_cancel here] at tail
    exact ⟨.fresh lane _ between.running between.idle act tail ⟨one, between.ticket, parity⟩,
      by rw [fuel_at between.idle between.running (touch_fetch tail).low.2]⟩

/-- A wave that has done `k` actions goes on with its work. -/
theorem settle {waves : Nat} {g : Group} {uses : Space → Nat → Use → Prop} {inside : Nat → Nat → Nat → Wave → Prop} {k t : Nat} {w : Wave}
    (serial : Serial waves C g (work k) uses (inside k)) (most : k ≤ prog.length) (between : Between t w) (parity : t < 2)
    (laid : Placed program rank w.pc (entries C work k (prog.drop k))) :
    Stage C program rank work inside prog k t w ∧ fuel rank w ≤ 5 + 2 * (work k).length := by
  cases code : work k with
  | nil =>
    have none : span (mark (work k)) = 0 := by rw [code]; rfl
    have := after_work (C := C) (work := work) (inside := inside) (prog := prog) most between parity (by rw [none]; exact laid) (by rw [none]; exact Nat.zero_le _)
    exact ⟨this.1, this.2⟩
  | cons entry more =>
    have some_ : 0 < (work k).length := by rw [code]; exact Nat.succ_pos _
    refine ⟨.working ⟨0, w.pc, some_, most, parity, laid, by simp, serial.enter t w between⟩, ?_⟩
    have get : (work k)[0]? = some entry := by rw [code]; rfl
    have first : (entries C work k (prog.drop k))[0]? = (mark (work k))[0]? := by
      cases prog.drop k <;> exact List.getElem?_append_left (by rw [mark, List.length_map, List.length_zipIdx]; exact some_)
    have at_ := (laid.fetch 0 (first.trans (mark_get get))).2
    rw [fuel_at between.idle between.running at_, code]
    rfl

/-- A wave with nothing outstanding takes a step, which stays in the stage and comes nearer to the next operation. -/
theorem Stage.advance {waves : Nat} {g : Group} {uses : Nat → Space → Nat → Use → Prop} {inside : Nat → Nat → Nat → Wave → Prop} {k t : Nat}
    {w : Wave} (serial : ∀ k ≤ prog.length, Serial waves C g (work k) (uses k) (inside k)) (fits : ∀ a ∈ prog, C.expected a.counter < 2 ^ 32 ∧
    C.place a.counter < if (C.home a.counter).isSome then 2 ^ 32 else 2 ^ 64) (stage : Stage C program rank work inside prog k t w)
    (running : w.status = .running) (idle : w.outstanding = []) (resting : ¬Working C program rank work inside prog k t w) :
    ∃ w', Machine.Issue program w w' ∧ Stage C program rank work inside prog k t w' ∧ fuel rank w' < fuel rank w := by
  cases stage with
  | ended done => rw [running] at done; cases done
  | sent lane p a queue op _ _ _ _ _ _ _ alone => rw [idle] at alone; cases alone
  | working within => exact absurd within resting
  | last _ _ all laid =>
    refine ⟨_, .exit running laid.1 rfl idle, .ended rfl idle all, ?_⟩
    rw [fuel_at idle running laid.2, fuel, ite_eq_right (by simp)]; decide
  | fresh lane a _ _ act laid base =>
    have fetch := touch_fetch laid
    obtain ⟨writes, effect, value, keeps⟩ := mov_effect base.alone 6 (w.pc + 2) (BitVec.ofNat 32 (C.place a.counter))
    refine ⟨_, step_regs running fetch.low.1 effect, .set lane w.pc 1 a running idle (.inl rfl) act laid rfl
      ⟨base.alone.keeps keeps (by simp), (keeps.2 0 (by simp)).trans base.ticket, base.parity⟩ value (by simp) (by simp), ?_⟩
    exact fuel_less idle running fetch.low.2 idle running rfl fetch.high.2 (by decide)
  | set lane p n a _ _ which act laid pc base low high data =>
    have fetch := touch_fetch laid
    rcases which with rfl | rfl | rfl
    · have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ fetch.high
      obtain ⟨writes, effect, value, keeps⟩ := mov_effect base.alone 7 (w.pc + 2) (BitVec.ofNat 32 (C.place a.counter / 2 ^ 32))
      have next : w.pc + 2 = p + 4 := by omega
      exact ⟨_, step_regs running first.1 effect, .set lane p 2 a running idle (.inr (.inl rfl)) act laid next
        ⟨base.alone.keeps keeps (by simp), (keeps.2 0 (by simp)).trans base.ticket, base.parity⟩
        ((congrArg (·[lane]) (keeps.1 6 (by simp))).trans low) (fun _ => value) (by simp),
        fuel_less idle running first.2 idle running next fetch.data.2 (by omega)⟩
    · have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ fetch.data
      obtain ⟨writes, effect, value, keeps⟩ := mov_effect base.alone 2 (w.pc + 2) (a.data C)
      have next : w.pc + 2 = p + 6 := by omega
      exact ⟨_, step_regs running first.1 effect, .set lane p 3 a running idle (.inr (.inr rfl)) act laid next
        ⟨base.alone.keeps keeps (by simp), (keeps.2 0 (by simp)).trans base.ticket, base.parity⟩
        ((congrArg (·[lane]) (keeps.1 6 (by simp))).trans low)
        (fun _ => (congrArg (·[lane]) (keeps.1 7 (by simp))).trans (high (by decide))) (fun _ => value),
        fuel_less idle running first.2 idle running next fetch.atomic.2 (by omega)⟩
    · have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ fetch.atomic
      have addressed : Addressed C a.counter lane w.regs := ⟨low, high (by decide)⟩
      obtain ⟨queue, op, line, effect, calm, -⟩ := touch_effect base.alone addressed (fits a (List.mem_of_getElem? act)).2 a.op
        (by cases a <;> simp [Act.op])
      have regs : ({ w.enqueue queue op with pc := w.pc + 2 } : Wave).regs = w.regs := Wave.enqueue_regs calm
      have status : ({ w.enqueue queue op with pc := w.pc + 2 } : Wave).status = .running := by cases queue <;> exact running
      have some_ : ({ w.enqueue queue op with pc := w.pc + 2 } : Wave).outstanding = [op] := by
        obtain ⟨⟨vm, lgkm⟩, flat⟩ : (w.vm = [] ∧ w.lgkm = []) ∧ w.flat = [] := by simpa [Wave.outstanding, and_assoc] using idle
        cases queue <;> simp [Wave.outstanding, Wave.enqueue, vm, lgkm, flat]
      refine ⟨_, .memory running first.1 (effect _), .sent lane p a queue op status act laid (by show w.pc + 2 = _; omega) ?_ ?_ ?_ some_ ?_, ?_⟩
      · rw [regs]; exact base
      · rw [regs]; exact addressed
      · rw [regs]; exact data rfl
      · rw [regs]; exact effect
      · have away : rank (w.pc + 2) = (2 * (work (k + 1)).length + 12, 0) := by
          rw [show w.pc + 2 = p + 8 by omega]; exact fetch.wait.2
        rw [fuel_at idle running first.2, fuel, ite_eq_left status, ite_eq_right (by rw [some_]; simp), some_]
        rw [show ({ w.enqueue queue op with pc := w.pc + 2 } : Wave).pc = w.pc + 2 from rfl, away]
        exact (by decide : 0 + 1 < 2)
  | arrived lane p off before a x _ _ next kind act laid pc alone reads ticket =>
    have fetch := touch_fetch laid
    have small := (fits a (List.mem_of_getElem? act)).1
    match off, reads with
    | 8, reads =>
      have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ fetch.wait
      have next' : w.pc + 1 = p + 9 := by omega
      refine ⟨_, waitAll_passes running first.1 idle, .arrived lane p 9 before a x running idle next kind act laid next' alone reads ticket, ?_⟩
      exact fuel_less idle running first.2 idle running next' fetch.read.2 (by omega)
    | 9, reads =>
      have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ fetch.read
      have next' : w.pc + 1 = p + 10 := by omega
      obtain ⟨value, keeps, -⟩ := set_s w.regs 2 ((w.regs.vgpr 4)[lane])
      refine ⟨_, step_regs running first.1 (read_only _ _ _ _ lane alone), .arrived lane p 10 before a x running idle next kind act laid next'
        (alone.keeps keeps (by simp)) (value.trans reads) ticket, ?_⟩
      exact fuel_less idle running first.2 idle running next' fetch.compare.2 (by omega)
    | 10, reads =>
      have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ fetch.compare
      have next' : w.pc + 2 = p + 12 := by omega
      refine ⟨_, step_regs running first.1 rfl, .arrived lane p 12 before a x running idle next kind act laid next' alone ?_ ticket, ?_⟩
      · show SCmp.geU32.eval (w.regs.sgpr 2) _ = _
        rw [show w.regs.sgpr 2 = x from reads]; exact bit_word small
      · exact fuel_less idle running first.2 idle running next' ((arrive_fetch laid kind).1).2 (by omega)
    | 12, reads =>
      obtain ⟨last, rest⟩ := arrive_fetch laid kind
      have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ last
      have next' : w.pc + 1 = p + 13 := by omega
      obtain ⟨value, keeps, -⟩ := set_s w.regs 0 (if w.regs.scc then 1 else 0)
      subst next
      have inside_ := (List.getElem?_eq_some_iff.mp act).1
      have small_ : t < 2 := ticket ▸ bit_lt _ _
      have moved : Between t { w with regs := w.regs.setAll [.s 0 (if w.regs.scc then 1 else 0)], pc := w.pc + 1 } :=
        ⟨running, idle, ⟨lane, alone.keeps keeps (by simp)⟩, by
          refine value.trans ?_
          rw [show w.regs.scc = _ from reads, ticket, bit]
          by_cases more : C.expected a.counter ≤ x.toNat <;> simp [more]⟩
      obtain ⟨stage, low⟩ := settle (serial _ inside_) inside_ moved small_ (next' ▸ rest)
      refine ⟨_, step_regs running first.1 rfl, stage, lt_of_le_of_lt low ?_⟩
      rw [fuel_at idle running first.2, Nat.succ_eq_add_one]; omega
  | looked lane p off here a x _ _ kind act laid pc base place data reads next =>
    have fetch := touch_fetch laid
    have small := (fits a (List.mem_of_getElem? act)).1
    obtain ⟨source, select, compare, branch, rest, operand⟩ := poll_fetch laid kind
    rcases reads with reads | ⟨rfl, reads⟩ | ⟨rfl, reads⟩
    · match off, reads with
      | 8, reads =>
        have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ fetch.wait
        have next' : w.pc + 1 = p + 9 := by omega
        refine ⟨_, waitAll_passes running first.1 idle, .looked lane p 9 here a x running idle kind act laid next' base place data (.inl reads) next, ?_⟩
        exact fuel_less idle running first.2 idle running next' fetch.read.2 (by omega)
      | 9, reads =>
        have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ fetch.read
        have next' : w.pc + 1 = p + 10 := by omega
        obtain ⟨value, keeps, -⟩ := set_s w.regs 2 ((w.regs.vgpr 4)[lane])
        refine ⟨_, step_regs running first.1 (read_only _ _ _ _ lane base.alone), .looked lane p 10 here a x running idle kind act laid next'
          ⟨base.alone.keeps keeps (by simp), (keeps.2 0 (by simp)).trans base.ticket, base.parity⟩ (place.keeps keeps (by simp) (by simp)) data (.inl (value.trans reads)) next, ?_⟩
        exact fuel_less idle running first.2 idle running next' fetch.compare.2 (by omega)
      | 10, reads =>
        have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ fetch.compare
        have next' : w.pc + 2 = p + 12 := by omega
        refine ⟨_, step_regs running first.1 rfl, .looked lane p 12 here a x running idle kind act laid next'
          ⟨base.alone, base.ticket, base.parity⟩ ⟨place.low, place.high⟩ data (.inl ?_) next, ?_⟩
        · show SCmp.geU32.eval (w.regs.sgpr 2) _ = _
          rw [show w.regs.sgpr 2 = x from reads]; exact bit_word small
        · exact fuel_less idle running first.2 idle running next' select.2 (by omega)
      | 12, reads =>
        have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ select
        have next' : w.pc + 1 = p + 13 := by omega
        obtain ⟨value, keeps, -⟩ := set_s w.regs 1 (if w.regs.scc then 1 else 0)
        refine ⟨_, step_regs running first.1 rfl, .looked lane p 13 here a x running idle kind act laid next'
          ⟨base.alone.keeps keeps (by simp), (keeps.2 0 (by simp)).trans base.ticket, base.parity⟩ (place.keeps keeps (by simp) (by simp)) data (.inr (.inl ⟨rfl, value.trans ?_⟩)) next, ?_⟩
        · rw [show w.regs.scc = _ from reads, bit]
          by_cases more : C.expected a.counter ≤ x.toNat <;> simp [more]
        · exact fuel_less idle running first.2 idle running next' compare.2 (by omega)
    · have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ compare
      have next' : w.pc + 1 = p + 14 := by omega
      refine ⟨_, step_regs running first.1 rfl, .looked lane p 14 here a x running idle kind act laid next'
        ⟨base.alone, base.ticket, base.parity⟩ ⟨place.low, place.high⟩ data (.inr (.inr ⟨rfl, ?_⟩)) next, ?_⟩
      · show SCmp.lgU32.eval (w.regs.sgpr 1) (w.regs.ssrc source) = _
        rw [reads, operand t w.regs base.ticket]
        exact compare_bits (bit_lt _ _) (against_lt a base.parity)
      · exact fuel_less idle running first.2 idle running next' branch.2 (by omega)
    · have first : program w.pc = _ ∧ rank w.pc = _ := pc ▸ branch
      by_cases over : bit (C.expected a.counter) x ≠ a.against t
      · rw [ite_eq_left over] at next
        subst next
        have next' : w.pc + 1 = p + 15 := by omega
        have effect : (Instr.cbranch .scc0 (-9)).effect w.regs (w.pc + 1) = .regs [] (w.pc + 1) := by
          simp [Instr.effect, Cond.eval, reads, over]
        have inside_ := (List.getElem?_eq_some_iff.mp act).1
        obtain ⟨stage, low⟩ := settle (w := { w with regs := w.regs.setAll [], pc := w.pc + 1 }) (serial _ inside_) inside_
          ⟨running, idle, ⟨lane, base.alone⟩, base.ticket⟩ base.parity (next' ▸ rest)
        refine ⟨_, step_regs running first.1 effect, stage, lt_of_le_of_lt low ?_⟩
        rw [fuel_at idle running first.2, Nat.succ_eq_add_one]; omega
      · rw [ite_eq_right over] at next
        subst next
        have effect : (Instr.cbranch .scc0 (-9)).effect w.regs (w.pc + 1) = .regs [] (p + 6) := by
          have back : (((w.pc + 1 : Nat) : Int) + -9).toNat = p + 6 := by omega
          simp only [Instr.effect, Cond.eval, reads, decide_eq_false over, Bool.not_false, ite_true]
          rw [back]
        refine ⟨_, step_regs running first.1 effect, .set lane p 3 a running idle (.inr (.inr rfl)) act laid rfl
          ⟨base.alone, base.ticket, base.parity⟩ place.low (fun _ => place.high) fun _ => data, ?_⟩
        exact fuel_less idle running first.2 idle running rfl fetch.atomic.2 (by omega)

theorem work_fetch {p k n : Nat} {w : Wave} (laid : Placed program rank p (entries C work k (prog.drop k))) (small : n < (work k).length)
    (pc : w.pc = p + (((work k).take n).map (·.2)).sum) :
    program w.pc = some (work k)[n] ∧ rank w.pc = (5 + 2 * ((work k).length - n), 5 + 2 * ((work k).length - n)) := by
  have length : (mark (work k)).length = (work k).length := by rw [mark, List.length_map, List.length_zipIdx]
  have marked : (entries C work k (prog.drop k))[n]? = (mark (work k))[n]? := by
    cases prog.drop k <;> exact List.getElem?_append_left (by rw [length]; exact small)
  have same : span ((entries C work k (prog.drop k)).take n) = (((work k).take n).map (·.2)).sum := by
    rw [← mark_span]
    congr 1
    cases prog.drop k <;> exact List.take_append_of_le_length (by rw [length]; exact small.le)
  have := laid.fetch n (marked.trans (mark_get (List.getElem?_eq_getElem small)))
  rwa [same, ← pc] at this

theorem Serial.fuel_inside {waves : Nat} {g : Group} {uses : Space → Nat → Use → Prop} {inside : Nat → Nat → Wave → Prop} {p k n t : Nat}
    {w : Wave} (serial : Serial waves C g (work k) uses inside) (holds : inside t n w) (small : n < (work k).length)
    (laid : Placed program rank p (entries C work k (prog.drop k))) (pc : w.pc = p + (((work k).take n).map (·.2)).sum) :
    fuel rank w = 5 + 2 * ((work k).length - n) + w.outstanding.length := by
  rw [fuel, ite_eq_left (serial.running t n w holds), (work_fetch laid small pc).2]
  by_cases idle : w.outstanding = []
  · rw [ite_eq_left idle, idle]; rfl
  · rw [ite_eq_right idle]

/-- Every step of a wave keeps the stage and comes nearer to the next operation on a counter. -/
theorem Stage.issue {waves : Nat} {g : Group} {uses : Nat → Space → Nat → Use → Prop} {inside : Nat → Nat → Nat → Wave → Prop} {k t : Nat}
    {w w' : Wave} (serial : ∀ k ≤ prog.length, Serial waves C g (work k) (uses k) (inside k)) (fits : ∀ a ∈ prog, C.expected a.counter < 2 ^ 32 ∧
    C.place a.counter < if (C.home a.counter).isSome then 2 ^ 32 else 2 ^ 64) (stage : Stage C program rank work inside prog k t w)
    (issue : Machine.Issue program w w') : Stage C program rank work inside prog k t w' ∧ fuel rank w' < fuel rank w := by
  by_cases resting : Working C program rank work inside prog k t w
  · obtain ⟨n, p, within, most, parity, laid, pc, holds⟩ := resting
    have mine := serial k most
    have get := List.getElem?_eq_getElem within
    have fetch := (work_fetch laid within pc).1
    obtain ⟨holds', pc', more⟩ := mine.issue t n w w' program _ holds get fetch issue
    have next : w'.pc = p + (((work k).take (n + 1)).map (·.2)).sum := by
      rw [pc', pc, List.take_add_one, get, List.map_append, List.sum_append]
      simp [Nat.add_assoc]
    have running := mine.running t _ w' holds'
    have before := (mine.fuel_inside holds within laid pc).ge
    by_cases over : n + 1 < (work k).length
    · refine ⟨.working ⟨n + 1, p, over, most, parity, laid, next, holds'⟩, lt_of_lt_of_le ?_ before⟩
      rw [mine.fuel_inside holds' over laid next]; omega
    · have whole : n + 1 = (work k).length := by omega
      rw [whole] at holds' next
      rw [List.take_length] at next
      have length : span (mark (work k)) = ((work k).map (·.2)).sum := by
        have := mark_span (work k) (work k).length
        rwa [List.take_length, List.take_of_length_le (by rw [mark, List.length_map, List.length_zipIdx])] at this
      obtain ⟨stage', low⟩ := after_work (C := C) (work := work) (inside := inside) (prog := prog) (k := k) (rank := rank) (program := program) most
        (mine.leave t w' holds') parity (by rw [next, length, Nat.add_sub_cancel]; exact laid) (by rw [next, length]; exact Nat.le_add_left _ _)
      exact ⟨stage', lt_of_le_of_lt low (lt_of_lt_of_le (by omega) before)⟩
  · by_cases idle : w.outstanding = []
    · obtain ⟨w'', issue', stage', less⟩ := stage.advance serial fits issue.running idle resting
      rw [issue_after issue, ← issue_after issue']
      exact ⟨stage', less⟩
    · cases stage with
      | working within => exact absurd within resting
      | fresh _ _ _ idle' | last _ idle' | set _ _ _ _ _ idle' | arrived _ _ _ _ _ _ _ idle' | looked _ _ _ _ _ _ _ idle' | ended _ idle' =>
        exact absurd idle' idle
      | sent lane p a queue op running act laid pc =>
        exact absurd (waitAll_issue (size := 1) (pc ▸ (touch_fetch laid).wait.1) issue).1 idle

/-! ### What an operation does -/

theorem read_away (memory : Memory) (place other : Nat) (value : Word) (apart : place + 4 ≤ other ∨ other + 4 ≤ place) :
    (memory.write place value).read other = memory.read other := by
  refine read_bytes _ _ _ fun k small => ?_
  rw [Memory.write, ite_eq_right (by omega), Memory.wordByte_read memory other k small]

theorem inc_value {size : Nat} (positive : 0 < size) (small : size < 2 ^ 31) (old : Word) (inside : old.toNat < 2 * size) :
    (AtomicOp.inc.eval old (phaseLimit size) 0).toNat = (old.toNat + 1) % (2 * size) := by
  have limit : (phaseLimit size).toNat = 2 * size - 1 := by rw [phaseLimit, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have value : (AtomicOp.inc.eval old (phaseLimit size) 0).toNat = if (phaseLimit size).toNat ≤ old.toNat then 0 else old.toNat + 1 :=
    atom_value_expected .inc false old (phaseLimit size) 0
  rw [value, limit]
  split_ifs
  · rw [show old.toNat + 1 = 2 * size by omega, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

variable {ι : Type} {start : Machine Group waves}

def stages (C : Counters Group) (program : Program) (rank : ι → Nat → Nat × Nat) (work : ι → Nat → List (Instr × Nat))
    (inside : ι → Nat → Nat → Nat → Wave → Prop) (site : ι → Group × Fin waves) (prog : ι → List Act) : Stages Group waves ι where
  counters := C
  site := site
  prog := prog
  stage i := Stage C program (rank i) (work i) (inside i) (prog i)
  fuel i := fuel (rank i)

/-- An operation that spares the counters leaves their words. -/
theorem spared_word {C : Counters Group} {m : Machine Group waves} {g : Group} {op : Pending} {result : Completion}
    (spared : C.Spared g op) (allowed : m.Allows g op result) (i : Fin waves) (rest : Wave) :
    ∀ o < C.number, C.word (m.complete g i op rest result) o = C.word m o := fun o known => by
  refine congrArg BitVec.toNat (read_bytes _ _ _ fun k small => ?_)
  rw [Memory.wordByte_read _ _ k small]
  unfold Counters.memory
  cases home : C.home o with
  | none =>
    have := spared o known (by simp [home]) k small
    rw [home] at this
    exact allowed.kept this
  | some h =>
    by_cases same : h = g
    · subst same
      have := spared o known (by simp [home]) k small
      rw [home] at this
      exact (congrFun (Function.update_self ..) _).trans (Pending.land_apart (allowed.order .lds) (m.lds h) this)
    · exact congrFun (Function.update_of_ne same ..) _

theorem lanewise_touches {atomic : Atomic} {space : Space} {byte : Nat}
    (touched : (Pending.lanewise atomic).WritesAt space byte ∨ (Pending.lanewise atomic).ReadsAt space byte) :
    ∃ lane place, atomic.address? lane = some place ∧ space = atomic.space ∧ place ≤ byte ∧ byte < place + atomic.size := by
  rcases touched with ⟨entry, member, low, high⟩ | ⟨entry, member, same, low, high⟩
  · simp only [Pending.written] at member
    split_ifs at member with here
    · obtain ⟨lane, -, found⟩ := List.mem_filterMap.mp member
      obtain ⟨place, address, rfl⟩ := Option.map_eq_some_iff.mp found
      exact ⟨lane, place, address, here.symm, low, high⟩
    · cases member
  · obtain ⟨lane, -, found⟩ := List.mem_filterMap.mp member
    obtain ⟨place, address, rfl⟩ := Option.map_eq_some_iff.mp found
    exact ⟨lane, place, address, same.symm, low, high⟩

/-- The bytes of the operation on a counter. -/
theorem touch_uses {C : Counters Group} {o : Nat} {lane : Fin 64} {r : Regs} (alone : Alone lane r) (addressed : Addressed C o lane r)
    (fits : C.place o < if (C.home o).isSome then 2 ^ 32 else 2 ^ 64) {op : AtomicOp} {queue : Queue} {pending : Pending} {next : Nat}
    (effect : (Instr.atomic op (some 4) (C.address o) 2 0).effect r next = .memory queue pending) :
    pending.isAtomic = true ∧ ∀ space byte, pending.WritesAt space byte ∨ pending.ReadsAt space byte →
      space = (if (C.home o).isSome then .lds else .global) ∧ C.place o ≤ byte ∧ byte < C.place o + 4 := by
  obtain ⟨location, queue', located, queued, -, space_, address⟩ := addressed.located fits
  simp only [Instr.effect, located, Location.issue, queued] at effect
  let atomic : Atomic := ⟨location.space, .word op (r.vgpr 2) (if op = .cmpswap then r.vgpr 0 else Vector.replicate 64 0),
    location.address 0, r.exec, some 4⟩
  obtain rfl : Pending.lanewise atomic = pending := by injection effect
  refine ⟨rfl, fun space byte touched => ?_⟩
  obtain ⟨other, place, found, same, low, high⟩ := lanewise_touches touched
  have on : r.exec[other] = true ∧ (location.address 0)[other] = some place := by
    have found : (if r.exec[other] then (location.address 0)[other] else none) = some place := found
    split_ifs at found with on
    exact ⟨on, found⟩
  obtain rfl := of_decide_eq_true ((alone other).symm.trans on.1)
  obtain rfl := Option.some.inj (address.symm.trans on.2)
  exact ⟨same.trans space_, low, high⟩

/-- An operation without a plain store to the counters keeps them written back. -/
theorem Counters.Clean.complete {C : Counters Group} {m : Machine Group waves} (clean : C.Clean m) {g : Group} {op : Pending} {result : Completion}
    (allowed : m.Allows g op result) (plain : ∀ o < C.number, C.home o = none → ∀ k < 4, ¬op.StoresAt .global (C.place o + k))
    (i : Fin waves) (rest : Wave) : C.Clean (m.complete g i op rest result) := fun o known home k small =>
  (clean o known home k small).complete allowed (plain o known home k small)

theorem Counters.Spared.stores {C : Counters Group} {g : Group} {op : Pending} (spared : C.Spared g op) :
    ∀ o < C.number, C.home o = none → ∀ k < 4, ¬op.StoresAt .global (C.place o + k) := fun o known home k small stores => by
  have := spared o known (by simp [home]) k small
  rw [home] at this
  exact this stores.writes

theorem Stage.cleans {C : Counters Group} {site : ι → Group × Fin waves} {prog : ι → List Act} {rank : ι → Nat → Nat × Nat}
    {work : ι → Nat → List (Instr × Nat)} {uses : ι → Nat → Space → Nat → Use → Prop} {inside : ι → Nat → Nat → Nat → Wave → Prop}
    (serial : ∀ i, ∀ k ≤ (prog i).length, Serial waves C (site i).1 (work i k) (uses i k) (inside i k)) (fits : C.Fits)
    (single : ∀ i, ∀ a ∈ prog i, a.Single C (site i).1) {i : ι} {k t : Nat} {m m' : Machine Group waves}
    {agent : Machine.Agent Group waves} (clean : C.Clean m)
    (stage : Stage C program (rank i) (work i) (inside i) (prog i) k t (m.wave (site i).1 (site i).2)) (acts : agent.Acts program m m')
    (serves : agent.Serves (site i).1 (site i).2) : C.Clean m' := by
  obtain ⟨before, op, after, rest, result, member, left, regs, status, pc', allowed, rfl⟩ := serves_takes acts serves
  have here : op ∈ (m.wave (site i).1 (site i).2).outstanding := by rw [member]; simp
  refine clean.complete allowed ?_ _ _
  cases stage with
  | working within =>
    obtain ⟨n, p, small, most, parity, laid, pc, holds⟩ := within
    exact ((serial i k most).spared t n _ holds op here).stores
  | fresh _ _ _ idle | last _ idle | set _ _ _ _ _ idle | arrived _ _ _ _ _ _ _ idle | looked _ _ _ _ _ _ _ idle | ended _ idle =>
    rw [idle] at here; cases here
  | sent lane p a queue op' running act laid pc base place data alone effect =>
    rw [alone, List.mem_singleton] at here
    subst here
    have known := (single i a (List.mem_of_getElem? act)).1
    have atomic := (touch_uses base.alone place (fits.small _ known).2.2 (effect 0)).1
    rintro _ _ _ _ _ ⟨entry, stored, -⟩
    cases op with
    | rmw | lanewise => simp [Pending.placed, Pending.stores] at stored
    | _ => cases atomic

theorem Stage.complete {C : Counters Group} {site : ι → Group × Fin waves} {prog : ι → List Act} {rank : ι → Nat → Nat × Nat}
    {work : ι → Nat → List (Instr × Nat)} {uses : ι → Nat → Space → Nat → Use → Prop} {inside : ι → Nat → Nat → Nat → Wave → Prop}
    (serial : ∀ i, ∀ k ≤ (prog i).length, Serial waves C (site i).1 (work i k) (uses i k) (inside i k)) (fits : C.Fits)
    (single : ∀ i, ∀ a ∈ prog i, a.Single C (site i).1) {i : ι} {k t : Nat} {m m' : Machine Group waves}
    {agent : Machine.Agent Group waves} (range : C.InRange m) (clean : C.Clean m)
    (stage : Stage C program (rank i) (work i) (inside i) (prog i) k t (m.wave (site i).1 (site i).2)) (acts : agent.Acts program m m')
    (serves : agent.Serves (site i).1 (site i).2) : Turn (stages C program rank work inside site prog) i k t m m' ∧ C.Clean m' := by
  refine and_comm.1 ⟨Stage.cleans serial fits single clean stage acts serves, ?_⟩
  obtain ⟨before, op, after, rest, result, member, left, regs, status, pc', allowed, rfl⟩ := serves_takes acts serves
  have busy : (m.wave (site i).1 (site i).2).outstanding ≠ [] := by rw [member]; simp
  cases stage with
  | working within =>
    obtain ⟨n, p, small, most, parity, laid, pc, holds⟩ := within
    have mine := serial i k most
    have spared := mine.spared t n _ holds op (by rw [member]; simp)
    have holds' := mine.complete t n m (site i).2 before op after rest result holds member left regs status allowed
    have pc'' : ((m.complete (site i).1 (site i).2 op rest result).wave (site i).1 (site i).2).pc = (m.wave (site i).1 (site i).2).pc := by
      rw [complete_wave]; exact pc'
    have left' : ((m.complete (site i).1 (site i).2 op rest result).wave (site i).1 (site i).2).outstanding = before ++ after := by
      rw [complete_wave]; exact left
    refine .other (fun o known => spared_word spared allowed _ _ o known) (.working ⟨n, p, small, most, parity, laid, pc''.trans pc, holds'⟩) ?_
    have here := mine.fuel_inside holds small laid pc
    have here' := mine.fuel_inside holds' small laid (pc''.trans pc)
    refine lt_of_eq_of_lt here' (lt_of_lt_of_eq ?_ here.symm)
    rw [left', member]; simp
  | fresh _ _ _ idle | last _ idle | set _ _ _ _ _ idle | arrived _ _ _ _ _ _ _ idle | looked _ _ _ _ _ _ _ idle | ended _ idle => exact absurd idle busy
  | sent lane p a queue op' running act laid pc base place data alone effect =>
    rw [alone] at member
    obtain ⟨rfl, rfl, rfl⟩ : before = [] ∧ after = [] ∧ op = op' := by
      cases before with
      | nil => cases member; exact ⟨rfl, rfl, rfl⟩
      | cons _ before => cases before <;> cases member
    obtain ⟨known, own, one⟩ := single i a (List.mem_of_getElem? act)
    obtain ⟨positive, small, low⟩ := fits.small _ known
    obtain ⟨queue', op', -, effect', -, lands⟩ := touch_effect base.alone place low a.op (by cases a <;> simp [Act.op])
    obtain rfl : op' = op := by have := (effect' 0).symm.trans (effect 0); injection this
    obtain ⟨memory, others, value, keeps⟩ := lands waves m _ (site i).2 rest result allowed own fun home b small => (clean _ known home b small).current _
    rw [regs] at keeps
    rw [data] at memory
    set m' := m.complete (site i).1 (site i).2 op' rest result
    have here : C.word m' a.counter = (a.op.eval ((C.memory m a.counter).read (C.place a.counter)) (a.data C) 0).toNat := by
      rw [Counters.word, memory, read_written]
    have wave : (m'.wave (site i).1 (site i).2).status = .running ∧ (m'.wave (site i).1 (site i).2).outstanding = [] ∧
        (m'.wave (site i).1 (site i).2).pc = p + 8 := by
      rw [show m'.wave (site i).1 (site i).2 = _ from complete_wave ..]
      exact ⟨status.trans running, left, pc'.trans pc⟩
    have base' : Base lane t (m'.wave (site i).1 (site i).2).regs :=
      ⟨base.alone.keeps keeps (by simp), (keeps.2 0 (by simp)).trans base.ticket, base.parity⟩
    have place' := place.keeps keeps (by simp) (by simp)
    have data' := (congrArg (·[lane]) (keeps.1 2 (by simp))).trans data
    have away : ∀ o < C.number, o ≠ a.counter → C.word m' o = C.word m o := fun o less other => by
      by_cases same : C.home a.counter = C.home o
      · have view (n : Machine Group waves) : C.memory n o = C.memory n a.counter := by unfold Counters.memory; rw [same]
        rw [Counters.word, view, memory, read_away _ _ _ _ (fits.apart _ known _ less (Ne.symm other) same), ← view]; rfl
      · rw [Counters.word, others o (Ne.symm same)]; rfl
    have quiet (still : (a.op.eval ((C.memory m a.counter).read (C.place a.counter)) (a.data C) 0) =
        (C.memory m a.counter).read (C.place a.counter)) : ∀ o < C.number, C.word m' o = C.word m o := fun o less => by
      by_cases other : o = a.counter
      · subst other; exact here.trans (congrArg BitVec.toNat still)
      · exact away o less other
    cases a with
    | arrive o amount =>
      obtain rfl := one o amount rfl
      refine .arrive o 1 known act ?_ (fun o' less other => away o' less other) (.arrived lane p 8 k _ _ wave.1 wave.2.1 rfl rfl act laid wave.2.2
        base'.alone value rfl)
      refine here.trans ?_
      exact inc_value positive small _ (range o known)
    | parity o q =>
      have next (k' : Nat) (h : k' = if bit (C.expected o) ((C.memory m o).read (C.place o)) ≠ q % 2 then k + 1 else k) :
          Stage C program (rank i) (work i) (inside i) (prog i) k' t (m'.wave (site i).1 (site i).2) :=
        .looked lane p 8 k _ _ wave.1 wave.2.1 rfl act laid wave.2.2 base' place' data' (.inl value) h
      exact .read o q known (.inl act) (quiet (BitVec.add_zero _)) (fun over => next _ (Eq.symm (ite_eq_left over)))
        fun again => next _ (Eq.symm (ite_eq_right (not_not.mpr again)))
    | round o =>
      have next (k' : Nat) (h : k' = if bit (C.expected o) ((C.memory m o).read (C.place o)) ≠ t then k + 1 else k) :
          Stage C program (rank i) (work i) (inside i) (prog i) k' t (m'.wave (site i).1 (site i).2) :=
        .looked lane p 8 k _ _ wave.1 wave.2.1 rfl act laid wave.2.2 base' place' data' (.inl value) h
      have parity := Nat.mod_eq_of_lt base.parity
      refine .read o t known (.inr ⟨act, rfl⟩) (quiet (BitVec.add_zero _)) (fun over => next _ ?_) fun again => next _ ?_
      · rw [parity] at over; exact Eq.symm (ite_eq_left over)
      · rw [parity] at again; exact Eq.symm (ite_eq_right (not_not.mpr again))

/-! ### Programs -/

/-- The program with these instructions from 0 on. -/
def layout : List (Instr × Nat) → Program
  | [], _ => none
  | (instr, size) :: code, pc => if pc = 0 then some (instr, size) else if size ≤ pc then layout code (pc - size) else none

theorem layout_skip : ∀ (before code : List (Instr × Nat)) (pc : Nat), (∀ entry ∈ before, 0 < entry.2) →
    layout (before ++ code) ((before.map (·.2)).sum + pc) = layout code pc
  | [], _, _, _ => by simp
  | (instr, size) :: before, code, pc, positive => by
    have some_ : 0 < size := positive _ (.head _)
    rw [List.cons_append, layout, List.map_cons, List.sum_cons, ite_eq_right (by simp only; omega), ite_eq_left (by simp only; omega),
      show size + (before.map (·.2)).sum + pc - size = (before.map (·.2)).sum + pc by omega]
    exact layout_skip before code pc fun entry mem => positive entry (.tail _ mem)

theorem layout_lays : ∀ (code before rest : List (Instr × Nat)), (∀ entry ∈ before ++ code, 0 < entry.2) →
    Lays (layout (before ++ (code ++ rest))) ((before.map (·.2)).sum) code
  | [], _, _, _ => trivial
  | (instr, size) :: code, before, rest, positive => by
    refine ⟨?_, ?_⟩
    · have := layout_skip before ((instr, size) :: code ++ rest) 0 fun entry mem => positive entry (List.mem_append_left _ mem)
      rw [Nat.add_zero] at this
      rw [this]; rfl
    · have := layout_lays code (before ++ [(instr, size)]) rest (by simpa using positive)
      simpa using this

theorem code_positive (C : Counters Group) (a : Act) : ∀ entry ∈ a.code C, 0 < entry.2 := by
  intro entry mem
  have all : (a.code C).all (fun entry => decide (0 < entry.2)) = true := by cases a <;> rfl
  exact of_decide_eq_true (List.all_eq_true.mp all entry mem)

theorem work_positive (C : Counters Group) (work : Nat → List (Instr × Nat)) : ∀ (k : Nat) (acts : List Act),
    (∀ k' ≤ k + acts.length, ∀ entry ∈ work k', 0 < entry.2) → ∀ entry ∈ workCode C work k acts, 0 < entry.2
  | k, [], positive, entry, mem => by
    rcases List.mem_append.mp mem with mem | mem
    · exact positive k (by simp) entry mem
    · rw [List.mem_singleton.mp mem]; decide
  | k, a :: acts, positive, entry, mem => by
    rw [workCode, List.append_assoc] at mem
    rcases List.mem_append.mp mem with mem | mem
    · exact positive k (by simp) entry mem
    · rcases List.mem_append.mp mem with mem | mem
      · exact code_positive C a entry mem
      · exact work_positive C work (k + 1) acts (fun k' small => positive k' (by simp at small ⊢; omega)) entry mem


/-- Ranks can be given to the places of code. -/
theorem placed_of_lays : ∀ (list : List Entry) (pc : Nat), (∀ entry ∈ list, 0 < entry.1.2) → Lays program pc (list.map Prod.fst) →
    ∃ rank, Placed program rank pc list
  | [], _, _, _ => ⟨fun _ => (0, 0), trivial⟩
  | entry :: list, pc, positive, laid => by
    obtain ⟨rank, placed⟩ := placed_of_lays list (pc + entry.1.2) (fun other member => positive other (.tail _ member)) laid.2
    have some_ := positive entry (.head _)
    have stays : ∀ (list : List Entry) (from' : Nat), pc < from' → Placed program rank from' list →
        Placed program (Function.update rank pc entry.2) from' list := by
      intro list
      induction list with
      | nil => exact fun _ _ _ => trivial
      | cons first list ih =>
        intro from' later placed
        exact ⟨placed.1, (Function.update_of_ne (by omega) _ _).trans placed.2.1, ih _ (by omega) placed.2.2⟩
    exact ⟨Function.update rank pc entry.2, laid.1, Function.update_self .., stays list _ (by omega) placed⟩

/-- The ranks can tell the last entry from all others. -/
theorem placed_marked : ∀ (list : List Entry) (pc : Nat), (∀ entry ∈ list, 0 < entry.1.2) → Lays program pc (list.map Prod.fst) →
    ∃ rank, Placed program rank pc list ∧ ∀ q, rank q = (0, 0) ∨ ∃ n entry, list[n]? = some entry ∧ q = pc + span (list.take n) ∧ rank q = entry.2
  | [], _, _, _ => ⟨fun _ => (0, 0), trivial, fun _ => .inl rfl⟩
  | entry :: list, pc, positive, laid => by
    obtain ⟨rank, placed, known⟩ := placed_marked list (pc + entry.1.2) (fun other member => positive other (.tail _ member)) laid.2
    have some_ := positive entry (.head _)
    have stays : ∀ (list : List Entry) (from' : Nat), pc < from' → Placed program rank from' list →
        Placed program (Function.update rank pc entry.2) from' list := by
      intro list
      induction list with
      | nil => exact fun _ _ _ => trivial
      | cons first list ih =>
        intro from' later placed
        exact ⟨placed.1, (Function.update_of_ne (by omega) _ _).trans placed.2.1, ih _ (by omega) placed.2.2⟩
    refine ⟨Function.update rank pc entry.2, ⟨laid.1, Function.update_self .., stays list _ (by omega) placed⟩, fun q => ?_⟩
    by_cases here : q = pc
    · subst here
      exact .inr ⟨0, entry, rfl, rfl, Function.update_self ..⟩
    · rw [Function.update_of_ne here]
      refine (known q).imp_right fun ⟨n, other, get, place, same⟩ => ⟨n + 1, other, get, ?_, same⟩
      rw [place, List.take_succ_cons]; simp [span, Nat.add_assoc]

/-! ### Where a wave is -/

theorem span_append (a b : List Entry) : span (a ++ b) = span a + span b := by simp [span]

theorem span_mark (code : List (Instr × Nat)) : span (mark code) = size code := by
  have := mark_span code code.length
  rwa [List.take_length, List.take_of_length_le (by rw [mark, List.length_map, List.length_zipIdx])] at this

theorem span_act (a : Act) (follows : Nat) : span (a.entries C follows) = size (a.code C) := by
  have := congrArg (List.map Prod.snd) (map_zipIdx_fst (fun n => (actRank follows n, 0)) (a.code C) 0)
  rw [List.map_map] at this
  exact congrArg List.sum this

theorem span_from {k : Nat} {a : Act} : span (actFrom C work prog k a) = size (a.code C) + span (entries C work (k + 1) (prog.drop (k + 1))) := by
  rw [actFrom, span_append, span_act]

theorem entries_act {k : Nat} {a : Act} (act : prog[k]? = some a) : entries C work k (prog.drop k) = mark (work k) ++ actFrom C work prog k a := by
  obtain ⟨small, rfl⟩ := List.getElem?_eq_some_iff.mp act
  rw [List.drop_eq_getElem_cons small, entries, actFrom]

theorem workAt_succ {first k : Nat} {a : Act} (act : prog[k]? = some a) :
    workAt C work prog first (k + 1) = actAt C work prog first k + size (a.code C) := by
  simp [workAt, actAt, List.range_succ, act, Nat.add_assoc]

/-- The entries before action `k` and those from there on are all. -/
theorem span_split (first : Nat) : ∀ k ≤ prog.length, workAt C work prog first k + span (entries C work k (prog.drop k)) = first + span (entries C work 0 prog)
  | 0, _ => by simp [workAt]
  | k + 1, small => by
    have act : prog[k]? = some prog[k] := List.getElem?_eq_getElem small
    have := span_split first k (Nat.le_of_succ_le small)
    rw [entries_act act, span_append, span_mark, span_from] at this
    rw [workAt_succ act, actAt]
    omega

theorem entries_last (k : Nat) (acts : List Act) : ∃ front, entries C work k acts = front ++ [((.endpgm, 1), (1, 0))] ∧ ∀ entry ∈ front, entry.2 ≠ (1, 0) := by
  have marks (k : Nat) : ∀ entry ∈ mark (work k), entry.2 ≠ (1, 0) := fun entry member same => by
    obtain ⟨source, -, rfl⟩ := List.mem_map.mp member
    have := congrArg Prod.fst same
    simp only at this; omega
  induction acts generalizing k with
  | nil => exact ⟨_, rfl, marks k⟩
  | cons a acts ih =>
    obtain ⟨front, same, others⟩ := ih (k + 1)
    refine ⟨mark (work k) ++ (a.entries C (work (k + 1)).length ++ front), by rw [entries, same]; simp only [List.append_assoc], fun entry member => ?_⟩
    rcases List.mem_append.mp member with member | member
    · exact marks k entry member
    rcases List.mem_append.mp member with member | member
    · intro same
      obtain ⟨source, inside, rfl⟩ := List.mem_map.mp member
      have short : source.2 < 10 := by
        have := (List.mem_zipIdx inside).2.1
        cases a <;> simpa [Act.code, touch, poll] using lt_of_lt_of_le this (by simp [Act.code, touch, poll])
      have := congrArg Prod.fst same
      simp only [actRank] at this
      split at this <;> omega
    · exact others entry member

theorem last_entry {k n : Nat} {acts : List Act} {entry : Entry} (get : (entries C work k acts)[n]? = some entry) (last : entry.2 = (1, 0)) :
    span ((entries C work k acts).take n) + 1 = span (entries C work k acts) := by
  obtain ⟨front, same, others⟩ := entries_last (C := C) (work := work) k acts
  rw [same] at get ⊢
  by_cases inside : n < front.length
  · rw [List.getElem?_append_left inside] at get
    exact absurd last (others entry (List.mem_of_getElem? get))
  · have bound := (List.getElem?_eq_some_iff.mp get).1
    rw [List.length_append, List.length_singleton] at bound
    obtain rfl : n = front.length := by omega
    rw [List.take_left, span_append]; rfl

/-- The program ends at one place only. -/
def Tied (C : Counters Group) (work : Nat → List (Instr × Nat)) (prog : List Act) (rank : Nat → Nat × Nat) (first : Nat) : Prop :=
  ∀ q, rank q = (1, 0) → q + 1 = first + span (entries C work 0 prog)

theorem Tied.place {first p : Nat} (tied : Tied C work prog rank first) {front : List Entry} (laid : Placed program rank p (front ++ [((.endpgm, 1), (1, 0))])) :
    p + span (front ++ [((.endpgm, 1), (1, 0))]) = first + span (entries C work 0 prog) := by
  have := tied _ laid.tail.2.1
  rw [span_append, ← this]; simp [span, Nat.add_assoc]

theorem Tied.begins {first p k : Nat} (tied : Tied C work prog rank first) (most : k ≤ prog.length)
    (laid : Placed program rank p (entries C work k (prog.drop k))) : p = workAt C work prog first k := by
  obtain ⟨front, same, -⟩ := entries_last (C := C) (work := work) k (prog.drop k)
  have here := tied.place (same ▸ laid)
  rw [← same, ← span_split first k most] at here
  omega

theorem Tied.act {first p k : Nat} {a : Act} (tied : Tied C work prog rank first) (act : prog[k]? = some a)
    (laid : Placed program rank p (actFrom C work prog k a)) : p = actAt C work prog first k := by
  have small := (List.getElem?_eq_some_iff.mp act).1
  obtain ⟨front, same, -⟩ := entries_last (C := C) (work := work) (k + 1) (prog.drop (k + 1))
  have whole : actFrom C work prog k a = (a.entries C (work (k + 1)).length ++ front) ++ [((.endpgm, 1), (1, 0))] := by
    rw [actFrom, same, List.append_assoc]
  have here := tied.place (whole ▸ laid)
  rw [← whole, ← span_split first k small.le, entries_act act, span_append, span_mark] at here
  rw [actAt]; omega

theorem act_size (a : Act) : size (a.code C) = if a.isArrive then 13 else 15 := by cases a <;> rfl

theorem Reads.within {size : Nat} {x : Word} {lane : Fin 64} {r : Regs} {off : Nat} (reads : Reads size x lane r off) : off ∈ [8, 9, 10, 12] := by
  unfold Reads at reads
  split at reads <;> first | exact reads.elim | simp

theorem Stage.stands {waves : Nat} {g : Group} {uses : Nat → Space → Nat → Use → Prop} {inside : Nat → Nat → Nat → Wave → Prop} {first k t : Nat} {w : Wave}
    (serial : ∀ k ≤ prog.length, Serial waves C g (work k) (uses k) (inside k))
    (sizes : ∀ a ∈ prog, C.expected a.counter < 2 ^ 32 ∧ C.place a.counter < if (C.home a.counter).isSome then 2 ^ 32 else 2 ^ 64)
    (tied : Tied C work prog rank first) (stage : Stage C program rank work inside prog k t w) : Stands C work prog first k w := by
  have inAct {k : Nat} {a : Act} (act : prog[k]? = some a) {off : Nat} (small : off < size (a.code C)) :
      actAt C work prog first k + off < workAt C work prog first (k + 1) := by rw [workAt_succ act]; omega
  cases stage with
  | working within =>
    obtain ⟨n, p, small, most, _, laid, pc, holds⟩ := within
    obtain rfl := tied.begins most laid
    have mine := serial k most
    have less : (((work k).take n).map (·.2)).sum < size (work k) := by
      have split : size (work k) = (((work k).take n).map (·.2)).sum + (((work k).drop n).map (·.2)).sum := by
        rw [← List.sum_append, ← List.map_append, List.take_append_drop]; rfl
      have some_ := mine.positive _ (List.getElem_mem small)
      rw [split, List.drop_eq_getElem_cons small, List.map_cons, List.sum_cons]; omega
    exact .before (mine.running t n w holds) most (by omega) (by rw [actAt]; omega) fun same => by rw [actAt] at same; omega
  | fresh lane a running idle act laid base =>
    have here := tied.act act laid
    exact .before running (List.getElem?_eq_some_iff.mp act).1.le (by rw [here, actAt]; omega) here.le fun _ => idle
  | last running idle all laid between parity most =>
    obtain rfl : k = prog.length := le_antisymm most all
    have here := tied _ laid.2
    have whole := span_split (C := C) (work := work) (prog := prog) first _ le_rfl
    have tail : span (entries C work prog.length (prog.drop prog.length)) = size (work prog.length) + 1 := by
      rw [List.drop_length, entries, span_append, span_mark]; rfl
    rw [tail] at whole
    exact .before running le_rfl (by omega) (by rw [actAt]; omega) fun _ => idle
  | set lane p n a running idle which act laid pc =>
    obtain rfl := tied.act act laid
    have := inAct act (off := 2 * n) (by rw [act_size]; split <;> omega)
    exact .within running (List.getElem?_eq_some_iff.mp act).1 ⟨2 * n, by simp; omega, pc⟩ (by omega) (fun busy => absurd idle busy) fun op member => by rw [idle] at member; cases member
  | sent lane p a queue op running act laid pc base place data alone effect =>
    obtain rfl := tied.act act laid
    have := inAct act (off := 8) (by rw [act_size]; split <;> omega)
    refine .within running (List.getElem?_eq_some_iff.mp act).1 ⟨8, by simp, pc⟩ (by omega) (fun _ => pc) fun op' member space byte writes => ?_
    rw [alone, List.mem_singleton] at member
    subst member
    exact ⟨a, act, (touch_uses base.alone place (sizes a (List.mem_of_getElem? act)).2 (effect 0)).2 space byte (.inl writes)⟩
  | arrived lane p off before a x running idle next kind act laid pc alone reads =>
    obtain rfl := tied.act act laid
    subst next
    have bounds := reads.within
    have := inAct act (off := off) (by rw [act_size, kind]; simp only [List.mem_cons, List.not_mem_nil, or_false] at bounds; simp only [ite_true]; omega)
    exact .behind before rfl running (List.getElem?_eq_some_iff.mp act).1 idle ⟨off, by simp at bounds ⊢; omega, pc⟩ (by omega)
  | looked lane p off here a x running idle kind act laid pc base place data reads next =>
    obtain rfl := tied.act act laid
    have bounds : off ∈ [8, 9, 10, 12, 13, 14] := by
      rcases reads with reads | ⟨rfl, -⟩ | ⟨rfl, -⟩
      · have := reads.within; simp at this ⊢; omega
      · simp
      · simp
    have low : 8 ≤ off ∧ off ≤ 14 := by simp at bounds; omega
    have := inAct act (off := off) (by rw [act_size, kind]; simp only [Bool.false_eq_true, ite_false]; omega)
    have small := (List.getElem?_eq_some_iff.mp act).1
    split at next
    · subst next
      exact .behind here rfl running small idle ⟨off, bounds, pc⟩ (by omega)
    · subst next
      exact .within running small ⟨off, by simp at bounds ⊢; omega, pc⟩ (by omega) (fun busy => absurd idle busy) fun op member => by rw [idle] at member; cases member
  | ended done idle all => exact .ended done idle all

/-- A wave that has not ended can take a step or has an operation outstanding. -/
theorem Stage.awake {g : Group} {uses : Nat → Space → Nat → Use → Prop} {inside : Nat → Nat → Nat → Wave → Prop} {prog : List Act} {rank : Nat → Nat × Nat}
    {work : Nat → List (Instr × Nat)} {k t : Nat} {w : Wave} (serial : ∀ k ≤ prog.length, Serial waves C g (work k) (uses k) (inside k))
    (sizes : ∀ a ∈ prog, C.expected a.counter < 2 ^ 32 ∧ C.place a.counter < if (C.home a.counter).isSome then 2 ^ 32 else 2 ^ 64)
    (stage : Stage C program rank work inside prog k t w) : (w.status = .done ∧ w.outstanding = [] ∧ prog.length ≤ k) ∨
      w.status = .running ∧ (w.outstanding ≠ [] ∨ ∃ w', Machine.Issue program w w') := by
  by_cases resting : Working C program rank work inside prog k t w
  · obtain ⟨n, p, small, most, parity, laid, pc, holds⟩ := resting
    have mine := serial k most
    refine .inr ⟨mine.running _ _ _ holds, mine.awake t n w program _ holds (List.getElem?_eq_getElem small) ?_⟩
    exact (work_fetch laid small pc).1
  · by_cases idle : w.outstanding = []
    · cases status : w.status with
      | running =>
        obtain ⟨w', issue, -⟩ := stage.advance serial sizes status idle resting
        exact .inr ⟨rfl, .inr ⟨w', issue⟩⟩
      | _ =>
        cases stage with
        | working within => exact absurd within resting
        | ended done _ all => exact .inl ⟨status.symm.trans done, idle, all⟩
        | fresh _ _ running | last running | set _ _ _ _ running | arrived _ _ _ _ _ _ running | looked _ _ _ _ _ _ running
        | sent _ _ _ _ _ running => rw [running] at status; cases status
    · cases stage with
      | working within => exact absurd within resting
      | fresh _ _ _ idle' | last _ idle' | set _ _ _ _ _ idle' | arrived _ _ _ _ _ _ _ idle' | looked _ _ _ _ _ _ _ idle'
      | ended _ idle' =>
        exact absurd idle' idle
      | sent _ _ _ _ _ running => exact .inr ⟨running, .inl idle⟩

/-- What a wave uses after `k` actions. -/
def Used (C : Counters Group) (prog : List Act) (uses : Nat → Space → Nat → Use → Prop) (k : Nat) (space : Space) (byte : Nat) (use : Use) : Prop :=
  uses k space byte use ∨ use = .atomic ∧ ∃ a, prog[k]? = some a ∧
    space = (if (C.home a.counter).isSome then .lds else .global) ∧ C.place a.counter ≤ byte ∧ byte < C.place a.counter + 4

theorem Stage.used {g : Group} {uses : Nat → Space → Nat → Use → Prop} {inside : Nat → Nat → Nat → Wave → Prop} {prog : List Act} {rank : Nat → Nat × Nat}
    {work : Nat → List (Instr × Nat)} {k t : Nat} {w : Wave} (serial : ∀ k ≤ prog.length, Serial waves C g (work k) (uses k) (inside k))
    (sizes : ∀ a ∈ prog, C.expected a.counter < 2 ^ 32 ∧ C.place a.counter < if (C.home a.counter).isSome then 2 ^ 32 else 2 ^ 64)
    (stage : Stage C program rank work inside prog k t w) {op : Pending} (member : op ∈ w.outstanding) (space : Space) (byte : Nat) :
    (op.WritesAt space byte → Used C prog uses k space byte (.of op .write)) ∧ (op.ReadsAt space byte → Used C prog uses k space byte (.of op .read)) := by
  cases stage with
  | working within =>
    obtain ⟨n, p, small, most, parity, laid, pc, holds⟩ := within
    have := (serial k most).uses t n w holds op member space byte
    exact ⟨fun writes => .inl (this.1 writes), fun reads => .inl (this.2 reads)⟩
  | fresh _ _ _ idle | last _ idle | set _ _ _ _ _ idle | arrived _ _ _ _ _ _ _ idle | looked _ _ _ _ _ _ _ idle | ended _ idle =>
    rw [idle] at member; cases member
  | sent lane p a queue op' running act laid pc base place data alone effect =>
    rw [alone, List.mem_singleton] at member
    subst member
    obtain ⟨atomic, touches⟩ := touch_uses base.alone place (sizes a (List.mem_of_getElem? act)).2 (effect 0)
    have all (h : op.WritesAt space byte ∨ op.ReadsAt space byte) (plain : Use) : Used C prog uses k space byte (.of op plain) :=
      .inr ⟨ite_eq_left atomic, a, act, touches space byte h⟩
    exact ⟨fun writes => all (.inl writes) _, fun reads => all (.inr reads) _⟩

theorem work_expected : WorkExpected := by
  intro Group _ waves ι program start C site prog work uses inside fits apart single serial ready quiet
  have sizes (i : ι) : ∀ a ∈ prog i, C.expected a.counter < 2 ^ 32 ∧ C.place a.counter < if (C.home a.counter).isSome then 2 ^ 32 else 2 ^ 64 :=
    fun a mem => let small := fits.small _ (single i a mem).1; ⟨small.2.1.trans (by decide), small.2.2⟩
  have ranks (i : ι) : ∃ rank, Placed program rank (start.wave (site i).1 (site i).2).pc (entries C (work i) 0 (prog i)) ∧
      Tied C (work i) (prog i) rank (start.wave (site i).1 (site i).2).pc := by
    suffices positive : ∀ entry ∈ entries C (work i) 0 (prog i), 0 < entry.1.2 by
      obtain ⟨rank, placed, known⟩ := placed_marked _ _ positive (by rw [entries_code]; exact ready.laid i)
      refine ⟨rank, placed, fun q last => ?_⟩
      rcases known q with none | ⟨n, entry, get, place, same⟩
      · rw [last] at none; cases none
      · rw [last] at same
        rw [place, Nat.add_assoc]
        congr 1
        exact last_entry get same.symm
    have codes := entries_code C (work i) 0 (prog i)
    intro entry member
    have inCode : entry.1 ∈ workCode C (work i) 0 (prog i) := by rw [← codes]; exact List.mem_map_of_mem member
    exact work_positive C (work i) 0 (prog i) (fun k small => (serial i k (by simpa using small)).positive) _ inCode
  choose rank placed tied using ranks
  refine ⟨stages C program rank work inside site prog, rfl, rfl, rfl, ⟨apart, fun o less => (fits.small o less).1, ready.zero, ready.clean, fun i => ?_, ?_, ?_, quiet, ?_⟩, ?_, ?_⟩
  · exact (settle (prog := prog i) (serial i 0 (Nat.zero_le _)) (Nat.zero_le _) (ready.between i) (by decide) (placed i)).1
  · intro i k t w w' stage issue
    exact stage.issue (serial i) (sizes i) issue
  · intro i k t m m' agent _ range clean stage acts serves
    exact Stage.complete serial fits single range clean stage acts serves
  · intro i k t w stage
    exact stage.awake (serial i) (sizes i)
  · intro i k t w stage
    exact stage.stands (serial i) (sizes i) (tied i)
  · intro i k t w stage op member space byte
    exact stage.used (serial i) (sizes i) member space byte

theorem no_work_expected : NoWorkExpected := by
  intro Group _ waves C g acts
  refine ⟨?_, ⟨by simp, fun _ _ h => h, fun _ _ h => h, fun _ _ _ h => h.running, by simp, by simp, ?_, ?_, ?_⟩⟩
  · suffices all : ∀ k, workCode C (fun _ => []) k acts = codeOf C acts from all 0
    induction acts with
    | nil => intro k; rfl
    | cons a acts ih =>
      intro k
      rw [workCode, ih, codeOf, codeOf, List.flatMap_cons, List.nil_append, List.append_assoc]
  · intro t n m i before op after rest result holds member
    rw [holds.idle] at member; simp at member
  · intro t n w holds op member; rw [holds.idle] at member; cases member
  · intro t n w holds op member; rw [holds.idle] at member; cases member

theorem join_expected : JoinExpected := by
  intro Group _ waves C g first second uses uses' inside inside' one two
  let both (t n : Nat) (w : Wave) : Prop := if n < first.length then inside t n w else inside' t (n - first.length) w
  have low {t n : Nat} {w : Wave} (small : n < first.length) : both t n w = inside t n w := ite_eq_left small
  have high {t n : Nat} {w : Wave} (big : ¬n < first.length) : both t n w = inside' t (n - first.length) w := ite_eq_right big
  -- After the first piece the wave has entered the second.
  have cross {t n : Nat} {w : Wave} (small : n ≤ first.length) (holds : inside t n w) : both t n w := by
    by_cases over : n < first.length
    · rw [low over]; exact holds
    · obtain rfl : n = first.length := by omega
      rw [high over, Nat.sub_self]; exact two.enter t w (one.leave t w holds)
  refine ⟨both, ⟨?_, fun t w between => cross (Nat.zero_le _) (one.enter t w between), fun t w holds => ?_, fun t n w holds => ?_,
    fun t n w w' program entry holds get fetch issue => ?_, fun t n w program entry holds get fetch => ?_,
    fun t n m i before op after rest result holds member left regs status allowed => ?_, fun t n w holds => ?_, fun t n w holds op member space byte => ?_⟩⟩
  · intro entry member
    rcases List.mem_append.mp member with member | member
    · exact one.positive _ member
    · exact two.positive _ member
  · rw [high (by simp), List.length_append, Nat.add_sub_cancel_left] at holds
    exact two.leave t w holds
  · by_cases small : n < first.length
    · rw [low small] at holds; exact one.running t n w holds
    · rw [high small] at holds; exact two.running t _ w holds
  · by_cases small : n < first.length
    · rw [low small] at holds
      rw [List.getElem?_append_left small] at get
      obtain ⟨holds', rest⟩ := one.issue t n w w' program entry holds get fetch issue
      exact ⟨cross small holds', rest⟩
    · rw [high small] at holds
      rw [List.getElem?_append_right (by omega)] at get
      obtain ⟨holds', rest⟩ := two.issue t _ w w' program entry holds get fetch issue
      refine ⟨?_, rest⟩
      rw [high (by omega), show n + 1 - first.length = n - first.length + 1 by omega]
      exact holds'
  · by_cases small : n < first.length
    · rw [low small] at holds
      rw [List.getElem?_append_left small] at get
      exact one.awake t n w program entry holds get fetch
    · rw [high small] at holds
      rw [List.getElem?_append_right (by omega)] at get
      exact two.awake t _ w program entry holds get fetch
  · by_cases small : n < first.length
    · rw [low small] at holds ⊢
      exact one.complete t n m i before op after rest result holds member left regs status allowed
    · rw [high small] at holds ⊢
      exact two.complete t _ m i before op after rest result holds member left regs status allowed
  · by_cases small : n < first.length
    · rw [low small] at holds; exact one.spared t n w holds
    · rw [high small] at holds; exact two.spared t _ w holds
  · by_cases small : n < first.length
    · rw [low small] at holds
      have := one.uses t n w holds op member space byte
      exact ⟨fun writes => .inl (this.1 writes), fun reads => .inl (this.2 reads)⟩
    · rw [high small] at holds
      have := two.uses t _ w holds op member space byte
      exact ⟨fun writes => .inr (this.1 writes), fun reads => .inr (this.2 reads)⟩

theorem work_ready_expected : WorkReadyExpected := by
  intro Group _ _ waves C work prog content positive empty
  let all := (Finset.univ : Finset (Group × Fin waves)).toList.flatMap fun i => workCode C (work i) 0 (prog i)
  have places (i : Group × Fin waves) : ∃ pc, Lays (layout all) pc (workCode C (work i) 0 (prog i)) := by
    obtain ⟨before, after, split⟩ := List.append_of_mem (Finset.mem_toList.mpr (Finset.mem_univ i))
    have parts : all = before.flatMap (fun i => workCode C (work i) 0 (prog i)) ++ (workCode C (work i) 0 (prog i) ++ after.flatMap fun i => workCode C (work i) 0 (prog i)) := by
      show (Finset.univ.toList).flatMap _ = _
      rw [split, List.flatMap_append, List.flatMap_cons]
    refine ⟨_, parts ▸ layout_lays _ _ _ fun entry mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨j, -, mem⟩ := List.mem_flatMap.mp mem
      exact work_positive C _ 0 _ (fun k _ => positive _ k) entry mem
    · exact work_positive C _ 0 _ (fun k _ => positive _ k) entry mem
  choose pc laid using places
  let regs : Regs := ⟨fun index => if index = execReg then 1 else 0, fun _ => Vector.replicate 64 0, false⟩
  have blank (place : Nat) : (Memory.read (fun _ => 0) place).toNat = 0 := by
    rw [read_bytes _ _ 0 fun k _ => by interval_cases k <;> rfl]; rfl
  refine ⟨layout all, { global := content, lds := fun _ _ => 0, wave := fun g i => { regs := regs, pc := pc (g, i) } },
    ⟨fun i => laid i, fun _ => ⟨rfl, rfl, ⟨0, ?_⟩, rfl⟩, fun o small => ?_, fun _ _ _ _ _ => Machine.settled_of_stale (fun _ _ _ _ => id) _⟩,
    fun m m' agent _ acts none_ => ?_, ⟨fun _ _ => nofun, fun _ _ => rfl, fun _ _ _ _ => id⟩, rfl⟩
  · show ∀ other : Fin 64, regs.exec[other] = decide (other = 0)
    decide
  · unfold Counters.word Counters.memory
    cases home : C.home o with
    | none => exact empty o small home
    | some => exact blank _
  · have local_ := Machine.locality_expected Group waves _ m m' agent acts
    cases agent with
    | vm h j | lgkm h j _ | flat h j _ => exact absurd rfl (none_ (h, j))
    | issue =>
      refine ⟨fun o _ => word_same C local_.1 local_.2.1 o, ?_⟩
      obtain ⟨-, -, rfl⟩ := acts
      exact id
    | barrier =>
      refine ⟨fun o _ => word_same C local_.1 local_.2.1 o, ?_⟩
      obtain ⟨-, -, rfl⟩ := acts
      exact id

end AMDGPU.Pipeline
