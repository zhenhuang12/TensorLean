import AMDGPU.Lowering.Instr.Poll
import AMDGPU.Reconstruct.PipelineCodeSpec
import AMDGPU.Reconstruct.PipelineRun
import AMDGPU.Reconstruct.Streams

/-! Proofs of the statements in `PipelineCodeSpec`. -/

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

/-- The atomic operation of one lane. -/
theorem touch_effect (r : Regs) (lane : Fin 64) (alone : Alone lane r) (op : AtomicOp) (plain : op ≠ .cmpswap) (next : Nat) :
    ∃ pending, (∀ next, (Instr.atomic op (some 4) (.lds 1 0) 2 0).effect r next = .memory .lgkm pending) ∧ pending.spills = [] ∧
      ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave)
        (result : Completion), m.Allows g pending result →
        let m' := m.complete g i pending rest result
        let place := ((r.vgpr 1)[lane]).toNat
        m'.lds g = (m.lds g).write place (op.eval ((m.lds g).read place) (r.vgpr 2)[lane] 0) ∧
          ((m'.wave g i).regs.vgpr 4)[lane] = (m.lds g).read place ∧ Keeps rest.regs (m'.wave g i).regs [4] [] := by
  obtain ⟨location, located, space, queue, address⟩ := lds_place r 1
  obtain ⟨pending, effect, -⟩ := atom_row_expected (Group := Unit) (waves := 0) r (.lds 1 0) location .lgkm op (some 4) 2 0 next
    located queue
  have effect' : ∀ next, (Instr.atomic op (some 4) (.lds 1 0) 2 0).effect r next = .memory .lgkm pending := by
    intro next
    rw [← effect]
    simp only [Instr.effect]
  refine ⟨pending, effect', Instr.atomic_calm effect, fun Group _ waves m g i rest result allowed => ?_⟩
  obtain ⟨pending', effect'', lands⟩ := atom_row_expected (Group := Group) (waves := waves) r (.lds 1 0) location .lgkm op (some 4)
    2 0 next located queue
  obtain rfl : pending' = pending := by
    have := effect''.symm.trans effect
    injection this
  obtain ⟨order, perm, memory, -, -, values, keeps⟩ := lands m g i rest result allowed
  obtain rfl := one_turn r lane (location.address 0) _ alone (address lane) order perm
  have on : r.exec[lane] = true := by rw [alone, decide_eq_true rfl]
  rw [space] at memory
  refine ⟨?_, ?_, keeps⟩
  · refine Eq.trans memory ?_
    simp only [List.foldl_cons, List.foldl_nil, atomTurn, address, plain, ite_false]
    rfl
  · rw [values 4 rfl lane, on, address]
    simp only [ite_true, List.takeWhile_cons, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ite_false, List.foldl_nil, space]
    rfl

/-! ### Where a wave is -/

/-- The bit that shows the parity. -/
def bit (size : Nat) (x : Word) : Nat := if size ≤ x.toNat then 1 else 0

/-- What an operation has read, on its way to `SCC`. The offset is that of the next instruction. -/
def Reads (size : Nat) (x : Word) (lane : Fin 64) (r : Regs) : Nat → Prop
  | 6 | 7 => (r.vgpr 4)[lane] = x
  | 8 => r.sgpr 2 = x
  | 10 => r.scc = decide (size ≤ x.toNat)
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
def Act.data (C : Counters) : Act → Word
  | .arrive o _ => phaseLimit (C.expected o)
  | _ => 0

/-- What the loop compares with. -/
def Act.against (t : Nat) : Act → Nat
  | .parity _ p => p % 2
  | _ => t

def Act.isArrive : Act → Bool
  | .arrive _ _ => true
  | _ => false

inductive Stage (C : Counters) (program : Program) (prog : List Act) (k t : Nat) (w : Wave) : Prop
  /-- Before the next action, or at the end. -/
  | fresh (lane : Fin 64) (running : w.status = .running) (idle : w.outstanding = [])
      (laid : Lays program w.pc (codeOf C (prog.drop k))) (base : Base lane t w.regs)
  /-- The address is set, and with `n = 2` the operand. -/
  | set (lane : Fin 64) (p n : Nat) (a : Act) (running : w.status = .running) (idle : w.outstanding = []) (which : n = 1 ∨ n = 2)
      (act : prog[k]? = some a) (laid : Lays program p (codeOf C (prog.drop k))) (pc : w.pc = p + 2 * n)
      (base : Base lane t w.regs) (place : (w.regs.vgpr 1)[lane] = BitVec.ofNat 32 (C.place a.counter))
      (data : n = 2 → (w.regs.vgpr 2)[lane] = a.data C)
  /-- The atomic operation is outstanding. -/
  | sent (lane : Fin 64) (p : Nat) (a : Act) (op : Pending) (running : w.status = .running)
      (act : prog[k]? = some a) (laid : Lays program p (codeOf C (prog.drop k))) (pc : w.pc = p + 6)
      (base : Base lane t w.regs) (place : (w.regs.vgpr 1)[lane] = BitVec.ofNat 32 (C.place a.counter))
      (data : (w.regs.vgpr 2)[lane] = a.data C) (alone : w.outstanding = [op])
      (effect : ∀ next, (Instr.atomic a.op (some 4) (.lds 1 0) 2 0).effect w.regs next = .memory .lgkm op)
  /-- An arrival is done, and its parity is on the way to `s0`. -/
  | arrived (lane : Fin 64) (p off before : Nat) (a : Act) (x : Word) (running : w.status = .running) (idle : w.outstanding = [])
      (next : k = before + 1) (kind : a.isArrive = true) (act : prog[before]? = some a)
      (laid : Lays program p (codeOf C (prog.drop before))) (pc : w.pc = p + off) (alone : Alone lane w.regs)
      (reads : Reads (C.expected a.counter) x lane w.regs off) (ticket : t = bit (C.expected a.counter) x)
  /-- The loop has read `x`. If that ends the wait, the wave is in its next stage already. -/
  | looked (lane : Fin 64) (p off here : Nat) (a : Act) (x : Word) (running : w.status = .running) (idle : w.outstanding = [])
      (kind : a.isArrive = false) (act : prog[here]? = some a) (laid : Lays program p (codeOf C (prog.drop here)))
      (pc : w.pc = p + off) (base : Base lane t w.regs) (place : (w.regs.vgpr 1)[lane] = BitVec.ofNat 32 (C.place a.counter))
      (data : (w.regs.vgpr 2)[lane] = a.data C)
      (reads : Reads (C.expected a.counter) x lane w.regs off ∨
        off = 11 ∧ w.regs.sgpr 1 = BitVec.ofNat 32 (bit (C.expected a.counter) x) ∨
        off = 12 ∧ w.regs.scc = decide (bit (C.expected a.counter) x ≠ a.against t))
      (next : k = if bit (C.expected a.counter) x ≠ a.against t then here + 1 else here)
  | ended (done : w.status = .done) (idle : w.outstanding = []) (all : prog.length ≤ k)

/-- The number of steps to the next operation or the end. -/
def Instr.rank : Instr → Nat
  | .vop1 _ dst _ => if dst = 1 then 3 else 2
  | .waitcnt _ _ => 9
  | .readfirstlane _ _ => 8
  | .scmp .geU32 _ _ => 7
  | .scselect32 _ _ _ => 6
  | .scmp _ _ _ => 5
  | .cbranch _ _ => 4
  | _ => 1

def fuel (program : Program) (w : Wave) : Nat :=
  if w.outstanding = [] ∧ w.status = .running then ((program w.pc).map fun entry => Instr.rank entry.1).getD 0 else 0

theorem fuel_at {w : Wave} {instr : Instr} {size : Nat} (idle : w.outstanding = []) (running : w.status = .running)
    (fetch : program w.pc = some (instr, size)) : fuel program w = Instr.rank instr := by
  simp [fuel, idle, running, fetch]

theorem fuel_less {w w' : Wave} {instr instr' : Instr} {size size' pc : Nat} (idle : w.outstanding = []) (running : w.status = .running)
    (fetch : program w.pc = some (instr, size)) (idle' : w'.outstanding = []) (running' : w'.status = .running) (here : w'.pc = pc)
    (fetch' : program pc = some (instr', size')) (less : Instr.rank instr' < Instr.rank instr) : fuel program w' < fuel program w := by
  subst here
  rw [fuel_at idle running fetch, fuel_at idle' running' fetch']
  exact less

variable {C : Counters} {prog : List Act}

theorem code_split {k : Nat} {a : Act} (act : prog[k]? = some a) :
    codeOf C (prog.drop k) = a.code C ++ codeOf C (prog.drop (k + 1)) := by
  obtain ⟨inside, rfl⟩ := List.getElem?_eq_some_iff.mp act
  rw [List.drop_eq_getElem_cons inside, codeOf, List.flatMap_cons, List.append_assoc]; rfl

/-- The first instructions are the same for all actions. -/
theorem code_touch (a : Act) : ∃ rest, a.code C = touch C a.counter a.op (a.data C) ++ rest := by
  cases a <;> exact ⟨_, rfl⟩

theorem touch_fetch {p k : Nat} {a : Act} (act : prog[k]? = some a) (laid : Lays program p (codeOf C (prog.drop k))) :
    program p = some (.vop1 .mov 1 (.scalar (.lit (BitVec.ofNat 32 (C.place a.counter)))), 2) ∧
    program (p + 2) = some (.vop1 .mov 2 (.scalar (.lit (a.data C))), 2) ∧
    program (p + 4) = some (.atomic a.op (some 4) (.lds 1 0) 2 0, 2) ∧ program (p + 6) = some (waitAll, 1) ∧
    program (p + 7) = some (.readfirstlane 2 4, 1) ∧
    program (p + 8) = some (.scmp .geU32 (.reg 2) (.lit (BitVec.ofNat 32 (C.expected a.counter))), 2) := by
  obtain ⟨rest, code⟩ := code_touch (C := C) a
  rw [code_split act, code, List.append_assoc] at laid
  exact ⟨laid.fetch 0 rfl, laid.fetch 1 rfl, laid.fetch 2 rfl, laid.fetch 3 rfl, laid.fetch 4 rfl, laid.fetch 5 rfl⟩

theorem arrive_fetch {p k : Nat} {a : Act} (act : prog[k]? = some a) (laid : Lays program p (codeOf C (prog.drop k)))
    (kind : a.isArrive = true) : program (p + 10) = some (.scselect32 0 (.lit 1) (.lit 0), 1) ∧
      Lays program (p + 11) (codeOf C (prog.drop (k + 1))) := by
  rw [code_split act] at laid
  cases a with
  | arrive => exact ⟨laid.fetch 6 rfl, laid.tail⟩
  | _ => cases kind

theorem poll_fetch {p k : Nat} {a : Act} (act : prog[k]? = some a) (laid : Lays program p (codeOf C (prog.drop k)))
    (kind : a.isArrive = false) : ∃ source, program (p + 10) = some (.scselect32 1 (.lit 1) (.lit 0), 1) ∧
      program (p + 11) = some (.scmp .lgU32 (.reg 1) source, 1) ∧ program (p + 12) = some (.cbranch .scc0 (-9), 1) ∧
      Lays program (p + 13) (codeOf C (prog.drop (k + 1))) ∧
      ∀ t (r : Regs), r.sgpr 0 = BitVec.ofNat 32 t → r.ssrc source = BitVec.ofNat 32 (a.against t) := by
  rw [code_split act] at laid
  cases a with
  | arrive => cases kind
  | parity o q => exact ⟨_, laid.fetch 6 rfl, laid.fetch 7 rfl, laid.fetch 8 rfl, laid.tail, fun _ _ _ => rfl⟩
  | round o => exact ⟨_, laid.fetch 6 rfl, laid.fetch 7 rfl, laid.fetch 8 rfl, laid.tail, fun _ _ ticket => ticket⟩

/-- A wave before its next action needs at most three steps to its operation. -/
theorem fresh_fuel {w : Wave} {k : Nat} (idle : w.outstanding = []) (running : w.status = .running)
    (laid : Lays program w.pc (codeOf C (prog.drop k))) : fuel program w ≤ 3 := by
  cases act : prog[k]? with
  | none =>
    rw [List.drop_eq_nil_of_le (List.getElem?_eq_none_iff.mp act)] at laid
    rw [fuel_at idle running laid.1]; decide
  | some a =>
    rw [fuel_at idle running (touch_fetch act laid).1]; simp [Instr.rank]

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

/-- A wave with nothing outstanding takes a step, which stays in the stage and comes nearer to the next operation. -/
theorem Stage.advance {k t : Nat} {w : Wave} (fits : ∀ a ∈ prog, C.expected a.counter < 2 ^ 32) (stage : Stage C program prog k t w)
    (running : w.status = .running) (idle : w.outstanding = []) :
    ∃ w', Machine.Issue program w w' ∧ Stage C program prog k t w' ∧ fuel program w' < fuel program w := by
  cases stage with
  | ended done => rw [running] at done; cases done
  | sent lane p a op _ _ _ _ _ _ _ alone => rw [idle] at alone; cases alone
  | fresh lane _ _ laid base =>
    cases act : prog[k]? with
    | none =>
      have all := List.getElem?_eq_none_iff.mp act
      rw [List.drop_eq_nil_of_le all] at laid
      refine ⟨_, .exit running laid.1 rfl idle, .ended rfl idle all, ?_⟩
      rw [fuel_at idle running laid.1, fuel, ite_eq_right (by simp)]; decide
    | some a =>
      have fetch := touch_fetch act laid
      obtain ⟨writes, effect, value, keeps⟩ := mov_effect base.alone 1 (w.pc + 2) (BitVec.ofNat 32 (C.place a.counter))
      refine ⟨_, step_regs running fetch.1 effect, .set lane w.pc 1 a running idle (.inl rfl) act laid rfl
        ⟨base.alone.keeps keeps (by simp), (keeps.2 0 (by simp)).trans base.ticket, base.parity⟩ value (by simp), ?_⟩
      exact fuel_less idle running fetch.1 idle running rfl fetch.2.1 (by simp [Instr.rank])
  | set lane p n a _ _ which act laid pc base place data =>
    have fetch := touch_fetch act laid
    rcases which with rfl | rfl
    · have first : program w.pc = _ := pc ▸ fetch.2.1
      obtain ⟨writes, effect, value, keeps⟩ := mov_effect base.alone 2 (w.pc + 2) (a.data C)
      have next : w.pc + 2 = p + 4 := by omega
      refine ⟨_, step_regs running first effect, .set lane p 2 a running idle (.inr rfl) act laid next
        ⟨base.alone.keeps keeps (by simp), (keeps.2 0 (by simp)).trans base.ticket, base.parity⟩
        ((congrArg (·[lane]) (keeps.1 1 (by simp))).trans place) fun _ => value, ?_⟩
      exact fuel_less idle running first idle running next fetch.2.2.1 (by simp [Instr.rank, waitAll])
    · have first : program w.pc = _ := pc ▸ fetch.2.2.1
      obtain ⟨op, effect, calm, -⟩ := touch_effect w.regs lane base.alone a.op (by cases a <;> simp [Act.op]) 0
      have regs : ({ w.enqueue .lgkm op with pc := w.pc + 2 } : Wave).regs = w.regs := Wave.enqueue_regs calm
      have some_ : ({ w.enqueue .lgkm op with pc := w.pc + 2 } : Wave).outstanding = [op] := by
        obtain ⟨⟨vm, lgkm⟩, flat⟩ : (w.vm = [] ∧ w.lgkm = []) ∧ w.flat = [] := by simpa [Wave.outstanding, and_assoc] using idle
        simp [Wave.outstanding, Wave.enqueue, vm, lgkm, flat]
      refine ⟨_, .memory running first (effect _), .sent lane p a op running act laid (by show w.pc + 2 = _; omega) ?_ ?_ ?_ some_ ?_, ?_⟩
      · rw [regs]; exact base
      · rw [regs]; exact place
      · rw [regs]; exact data rfl
      · rw [regs]; exact effect
      · rw [fuel_at idle running first, fuel, ite_eq_right (by simp [some_])]
        simp [Instr.rank]
  | arrived lane p off before a x _ _ next kind act laid pc alone reads ticket =>
    have fetch := touch_fetch act laid
    have small := fits a (List.mem_of_getElem? act)
    match off, reads with
    | 6, reads =>
      have first : program w.pc = _ := pc ▸ fetch.2.2.2.1
      have next' : w.pc + 1 = p + 7 := by omega
      refine ⟨_, waitAll_passes running first idle, .arrived lane p 7 before a x running idle next kind act laid next' alone reads ticket, ?_⟩
      exact fuel_less idle running first idle running next' fetch.2.2.2.2.1 (by simp [Instr.rank, waitAll])
    | 7, reads =>
      have first : program w.pc = _ := pc ▸ fetch.2.2.2.2.1
      have next' : w.pc + 1 = p + 8 := by omega
      obtain ⟨value, keeps, -⟩ := set_s w.regs 2 ((w.regs.vgpr 4)[lane])
      refine ⟨_, step_regs running first (read_only _ _ _ _ lane alone), .arrived lane p 8 before a x running idle next kind act laid next'
        (alone.keeps keeps (by simp)) (value.trans reads) ticket, ?_⟩
      exact fuel_less idle running first idle running next' fetch.2.2.2.2.2 (by simp [Instr.rank, waitAll])
    | 8, reads =>
      have first : program w.pc = _ := pc ▸ fetch.2.2.2.2.2
      have next' : w.pc + 2 = p + 10 := by omega
      refine ⟨_, step_regs running first rfl, .arrived lane p 10 before a x running idle next kind act laid next' alone ?_ ticket, ?_⟩
      · show SCmp.geU32.eval (w.regs.sgpr 2) _ = _
        rw [show w.regs.sgpr 2 = x from reads]; exact bit_word small
      · exact fuel_less idle running first idle running next' ((arrive_fetch act laid kind).1) (by simp [Instr.rank, waitAll])
    | 10, reads =>
      obtain ⟨last, rest⟩ := arrive_fetch act laid kind
      have first : program w.pc = _ := pc ▸ last
      have next' : w.pc + 1 = p + 11 := by omega
      obtain ⟨value, keeps, -⟩ := set_s w.regs 0 (if w.regs.scc then 1 else 0)
      subst next
      have laid' : Lays program (w.pc + 1) (codeOf C (prog.drop (before + 1))) := next' ▸ rest
      refine ⟨_, step_regs running first rfl, .fresh lane running idle laid' ⟨alone.keeps keeps (by simp), ?_, ticket ▸ bit_lt _ _⟩, ?_⟩
      · refine value.trans ?_
        rw [show w.regs.scc = _ from reads, ticket, bit]
        by_cases more : C.expected a.counter ≤ x.toNat <;> simp [more]
      · refine lt_of_le_of_lt (fresh_fuel ?_ ?_ laid') ?_
        · exact idle
        · exact running
        · rw [fuel_at idle running first]; decide
  | looked lane p off here a x _ _ kind act laid pc base place data reads next =>
    have fetch := touch_fetch act laid
    have small := fits a (List.mem_of_getElem? act)
    obtain ⟨source, select, compare, branch, rest, operand⟩ := poll_fetch act laid kind
    rcases reads with reads | ⟨rfl, reads⟩ | ⟨rfl, reads⟩
    · match off, reads with
      | 6, reads =>
        have first : program w.pc = _ := pc ▸ fetch.2.2.2.1
        have next' : w.pc + 1 = p + 7 := by omega
        refine ⟨_, waitAll_passes running first idle, .looked lane p 7 here a x running idle kind act laid next' base place data (.inl reads) next, ?_⟩
        exact fuel_less idle running first idle running next' fetch.2.2.2.2.1 (by simp [Instr.rank, waitAll])
      | 7, reads =>
        have first : program w.pc = _ := pc ▸ fetch.2.2.2.2.1
        have next' : w.pc + 1 = p + 8 := by omega
        obtain ⟨value, keeps, -⟩ := set_s w.regs 2 ((w.regs.vgpr 4)[lane])
        refine ⟨_, step_regs running first (read_only _ _ _ _ lane base.alone), .looked lane p 8 here a x running idle kind act laid next'
          ⟨base.alone.keeps keeps (by simp), (keeps.2 0 (by simp)).trans base.ticket, base.parity⟩ place data (.inl (value.trans reads)) next, ?_⟩
        exact fuel_less idle running first idle running next' fetch.2.2.2.2.2 (by simp [Instr.rank, waitAll])
      | 8, reads =>
        have first : program w.pc = _ := pc ▸ fetch.2.2.2.2.2
        have next' : w.pc + 2 = p + 10 := by omega
        refine ⟨_, step_regs running first rfl, .looked lane p 10 here a x running idle kind act laid next'
          ⟨base.alone, base.ticket, base.parity⟩ place data (.inl ?_) next, ?_⟩
        · show SCmp.geU32.eval (w.regs.sgpr 2) _ = _
          rw [show w.regs.sgpr 2 = x from reads]; exact bit_word small
        · exact fuel_less idle running first idle running next' select (by simp [Instr.rank, waitAll])
      | 10, reads =>
        have first : program w.pc = _ := pc ▸ select
        have next' : w.pc + 1 = p + 11 := by omega
        obtain ⟨value, keeps, -⟩ := set_s w.regs 1 (if w.regs.scc then 1 else 0)
        refine ⟨_, step_regs running first rfl, .looked lane p 11 here a x running idle kind act laid next'
          ⟨base.alone.keeps keeps (by simp), (keeps.2 0 (by simp)).trans base.ticket, base.parity⟩ place data (.inr (.inl ⟨rfl, value.trans ?_⟩)) next, ?_⟩
        · rw [show w.regs.scc = _ from reads, bit]
          by_cases more : C.expected a.counter ≤ x.toNat <;> simp [more]
        · exact fuel_less idle running first idle running next' compare (by simp [Instr.rank, waitAll])
    · have first : program w.pc = _ := pc ▸ compare
      have next' : w.pc + 1 = p + 12 := by omega
      refine ⟨_, step_regs running first rfl, .looked lane p 12 here a x running idle kind act laid next'
        ⟨base.alone, base.ticket, base.parity⟩ place data (.inr (.inr ⟨rfl, ?_⟩)) next, ?_⟩
      · show SCmp.lgU32.eval (w.regs.sgpr 1) (w.regs.ssrc source) = _
        rw [reads, operand t w.regs base.ticket]
        exact compare_bits (bit_lt _ _) (against_lt a base.parity)
      · exact fuel_less idle running first idle running next' branch (by simp [Instr.rank, waitAll])
    · have first : program w.pc = _ := pc ▸ branch
      by_cases over : bit (C.expected a.counter) x ≠ a.against t
      · rw [ite_eq_left over] at next
        subst next
        have next' : w.pc + 1 = p + 13 := by omega
        have effect : (Instr.cbranch .scc0 (-9)).effect w.regs (w.pc + 1) = .regs [] (w.pc + 1) := by
          simp [Instr.effect, Cond.eval, reads, over]
        have laid' : Lays program (w.pc + 1) (codeOf C (prog.drop (here + 1))) := next' ▸ rest
        refine ⟨_, step_regs running first effect, .fresh lane running idle laid' ⟨base.alone, base.ticket, base.parity⟩, ?_⟩
        refine lt_of_le_of_lt (fresh_fuel ?_ ?_ laid') ?_
        · exact idle
        · exact running
        · rw [fuel_at idle running first]; decide
      · rw [ite_eq_right over] at next
        subst next
        have effect : (Instr.cbranch .scc0 (-9)).effect w.regs (w.pc + 1) = .regs [] (p + 4) := by
          have back : (((w.pc + 1 : Nat) : Int) + -9).toNat = p + 4 := by omega
          simp only [Instr.effect, Cond.eval, reads, decide_eq_false over, Bool.not_false, ite_true]
          rw [back]
        refine ⟨_, step_regs running first effect, .set lane p 2 a running idle (.inr rfl) act laid rfl
          ⟨base.alone, base.ticket, base.parity⟩ place fun _ => data, ?_⟩
        exact fuel_less idle running first idle running rfl fetch.2.2.1 (by simp [Instr.rank])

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

variable {g : Group} {start : Machine Group waves}

def stages (C : Counters) (program : Program) (prog : Fin waves → List Act) : Stages waves where
  counters := C
  prog := prog
  stage i := Stage C program (prog i)
  fuel _ := fuel program

theorem Stage.complete {C : Counters} {prog : Fin waves → List Act} (fits : C.Fits) (single : ∀ i, ∀ a ∈ prog i, a.Single C)
    {i : Fin waves} {k t : Nat} {m m' : Machine Group waves} {agent : Machine.Agent Group waves} (range : C.InRange m g)
    (stage : Stage C program (prog i) k t (m.wave g i)) (acts : agent.Acts program m m') (serves : agent.Serves g i) :
    Turn (stages C program prog) g i k t m m' := by
  obtain ⟨before, op, after, rest, result, member, left, regs, status, pc', allowed, rfl⟩ := serves_takes acts serves
  have busy : (m.wave g i).outstanding ≠ [] := by rw [member]; simp
  cases stage with
  | fresh _ _ idle | set _ _ _ _ _ idle | arrived _ _ _ _ _ _ _ idle | looked _ _ _ _ _ _ _ idle | ended _ idle => exact absurd idle busy
  | sent lane p a op' running act laid pc base place data alone effect =>
    rw [alone] at member
    obtain ⟨rfl, rfl, rfl⟩ : before = [] ∧ after = [] ∧ op = op' := by
      cases before with
      | nil => cases member; exact ⟨rfl, rfl, rfl⟩
      | cons _ before => cases before <;> cases member
    obtain ⟨op', effect', -, lands⟩ := touch_effect (m.wave g i).regs lane base.alone a.op (by cases a <;> simp [Act.op]) 0
    obtain rfl : op' = op := by have := (effect' 0).symm.trans (effect 0); injection this
    obtain ⟨memory, value, keeps⟩ := lands Group waves m g i rest result allowed
    rw [regs] at keeps
    obtain ⟨known, one⟩ := single i a (List.mem_of_getElem? act)
    obtain ⟨positive, small, low⟩ := fits.small _ known
    have address : (((m.wave g i).regs.vgpr 1)[lane]).toNat = C.place a.counter := by
      rw [place, BitVec.toNat_ofNat, Nat.mod_eq_of_lt low]
    rw [address] at memory value
    rw [data] at memory
    set m' := m.complete g i op' rest result
    have here : C.word m' g a.counter = (a.op.eval ((m.lds g).read (C.place a.counter)) (a.data C) 0).toNat := by
      rw [Counters.word, memory, read_written]
    have wave : (m'.wave g i).status = .running ∧ (m'.wave g i).outstanding = [] ∧ (m'.wave g i).pc = p + 6 := by
      rw [show m'.wave g i = _ from complete_wave ..]
      exact ⟨status.trans running, left, pc'.trans pc⟩
    have base' : Base lane t (m'.wave g i).regs :=
      ⟨base.alone.keeps keeps (by simp), (keeps.2 0 (by simp)).trans base.ticket, base.parity⟩
    have away : ∀ o < C.number, o ≠ a.counter → C.word m' g o = C.word m g o := fun o less other => by
      rw [Counters.word, memory, read_away _ _ _ _ (fits.apart _ known _ less (Ne.symm other))]; rfl
    cases a with
    | arrive o amount =>
      obtain rfl := one o amount rfl
      refine .arrive o 1 known act ?_ (fun o' less other => away o' less other) (.arrived lane p 6 k _ _ wave.1 wave.2.1 rfl rfl act laid wave.2.2
        base'.alone value rfl)
      refine here.trans ?_
      exact inc_value positive small _ (range o known)
    | parity o q =>
      have same : ∀ o' < C.number, C.word m' g o' = C.word m g o' := fun o' less => by
        by_cases other : o' = o
        · subst other
          exact here.trans (congrArg BitVec.toNat (BitVec.add_zero _))
        · exact away o' less other
      have next (k' : Nat) (h : k' = if bit (C.expected o) ((m.lds g).read (C.place o)) ≠ q % 2 then k + 1 else k) :
          Stage C program (prog i) k' t (m'.wave g i) :=
        .looked lane p 6 k _ _ wave.1 wave.2.1 rfl act laid wave.2.2 base' ((congrArg (·[lane]) (keeps.1 1 (by simp))).trans place)
          ((congrArg (·[lane]) (keeps.1 2 (by simp))).trans data) (.inl value) h
      exact .read o q known (.inl act) same (fun over => next _ (Eq.symm (ite_eq_left over))) fun again => next _ (Eq.symm (ite_eq_right (not_not.mpr again)))
    | round o =>
      have same : ∀ o' < C.number, C.word m' g o' = C.word m g o' := fun o' less => by
        by_cases other : o' = o
        · subst other
          exact here.trans (congrArg BitVec.toNat (BitVec.add_zero _))
        · exact away o' less other
      have next (k' : Nat) (h : k' = if bit (C.expected o) ((m.lds g).read (C.place o)) ≠ t then k + 1 else k) :
          Stage C program (prog i) k' t (m'.wave g i) :=
        .looked lane p 6 k _ _ wave.1 wave.2.1 rfl act laid wave.2.2 base' ((congrArg (·[lane]) (keeps.1 1 (by simp))).trans place)
          ((congrArg (·[lane]) (keeps.1 2 (by simp))).trans data) (.inl value) h
      have parity := Nat.mod_eq_of_lt base.parity
      refine .read o t known (.inr ⟨act, rfl⟩) same (fun over => next _ ?_) fun again => next _ ?_
      · rw [parity] at over; exact Eq.symm (ite_eq_left over)
      · rw [parity] at again; exact Eq.symm (ite_eq_right (not_not.mpr again))

theorem code_expected : CodeExpected := by
  intro Group _ waves program g start C prog fits single ready
  have sizes (i : Fin waves) : ∀ a ∈ prog i, C.expected a.counter < 2 ^ 32 := fun a mem =>
    (fits.small _ (single i a mem).1).2.1.trans (by decide)
  refine ⟨stages C program prog, rfl, rfl, fun o less => (fits.small o less).1, ready.zero, fun i => ?_, ?_, ?_, ?_⟩
  · obtain ⟨lane, one⟩ := ready.one i
    exact .fresh lane (ready.running i) (ready.idle i) (ready.laid i) ⟨one, ready.ticket i, by decide⟩
  · intro i k t w w' stage issue
    by_cases idle : w.outstanding = []
    · obtain ⟨w'', issue', stage', less⟩ := stage.advance (sizes i) issue.running idle
      rw [issue_after issue, ← issue_after issue']
      exact ⟨stage', less⟩
    · cases stage with
      | fresh _ _ idle' | set _ _ _ _ _ idle' | arrived _ _ _ _ _ _ _ idle' | looked _ _ _ _ _ _ _ idle' | ended _ idle' =>
        exact absurd idle' idle
      | sent lane p a op running act laid pc =>
        exact absurd (waitAll_issue (size := 1) (pc ▸ (touch_fetch act laid).2.2.2.1) issue).1 idle
  · intro i k t m m' agent _ range stage acts serves
    exact Stage.complete fits single range stage acts serves
  · intro i k t w stage
    by_cases idle : w.outstanding = []
    · cases status : w.status with
      | running =>
        obtain ⟨w', issue, -⟩ := stage.advance (sizes i) status idle
        exact .inr ⟨rfl, .inr ⟨w', issue⟩⟩
      | _ =>
        cases stage with
        | ended done _ all => exact .inl ⟨status.symm.trans done, idle, all⟩
        | fresh _ running | set _ _ _ _ running | arrived _ _ _ _ _ _ running | looked _ _ _ _ _ _ running | sent _ _ _ _ running =>
          rw [running] at status; cases status
    · cases stage with
      | fresh _ _ idle' | set _ _ _ _ _ idle' | arrived _ _ _ _ _ _ _ idle' | looked _ _ _ _ _ _ _ idle' | ended _ idle' =>
        exact absurd idle' idle
      | sent _ _ _ _ running => exact .inr ⟨running, .inl idle⟩

/-! ### Programs and counters -/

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

theorem code_positive (C : Counters) (acts : List Act) : ∀ entry ∈ codeOf C acts, 0 < entry.2 := by
  intro entry mem
  rcases List.mem_append.mp mem with mem | mem
  · obtain ⟨a, -, mem⟩ := List.mem_flatMap.mp mem
    have all : (a.code C).all (fun entry => decide (0 < entry.2)) = true := by cases a <;> rfl
    exact of_decide_eq_true (List.all_eq_true.mp all entry mem)
  · rw [List.mem_singleton.mp mem]; decide

theorem ready_expected : ReadyExpected := by
  intro waves C prog
  let all := (List.finRange waves).flatMap fun i => codeOf C (prog i)
  have places (i : Fin waves) : ∃ pc, Lays (layout all) pc (codeOf C (prog i)) := by
    obtain ⟨before, after, split⟩ := List.append_of_mem (List.mem_finRange i)
    have parts : all = before.flatMap (fun i => codeOf C (prog i)) ++ (codeOf C (prog i) ++ after.flatMap fun i => codeOf C (prog i)) := by
      show (List.finRange waves).flatMap _ = _
      rw [split, List.flatMap_append, List.flatMap_cons]
    refine ⟨_, parts ▸ layout_lays _ _ _ fun entry mem => ?_⟩
    rcases List.mem_append.mp mem with mem | mem
    · obtain ⟨j, -, mem⟩ := List.mem_flatMap.mp mem
      exact code_positive C _ entry mem
    · exact code_positive C _ entry mem
  choose pc laid using places
  let regs : Regs := ⟨fun index => if index = execReg then 1 else 0, fun _ => Vector.replicate 64 0, false⟩
  refine ⟨layout all, { global := fun _ => 0, lds := fun _ _ => 0, wave := fun _ i => { regs := regs, pc := pc i } }, laid, fun _ => rfl, fun _ => rfl,
    fun _ => ⟨0, ?_⟩, fun _ => rfl, fun o _ => ?_⟩
  · show ∀ other : Fin 64, regs.exec[other] = decide (other = 0)
    decide
  · show (Memory.read (fun _ => 0) (C.place o)).toNat = 0
    rw [read_bytes _ _ 0 fun k _ => by interval_cases k <;> rfl]; rfl

theorem streams_end_expected : StreamsEndExpected := by
  intro ι _ _ S waves wave C valid fits known sizes Group _ program g start ready
  let T : Streams (Fin waves) := { S with
    producer := fun i => S.producer (wave i)
    consumer := fun i => S.consumer (wave i)
    member := fun i => S.member (wave i) }
  have V : T.Valid :=
    { slots := valid.slots
      ahead := valid.ahead
      producer := fun r h => let ⟨i, p⟩ := valid.producer r h; ⟨wave.symm i, by simpa [T] using p⟩
      consumer := fun r h => let ⟨i, p⟩ := valid.consumer r h; ⟨wave.symm i, by simpa [T] using p⟩
      member := fun b h => let ⟨i, p⟩ := valid.member b h; ⟨wave.symm i, by simpa [T] using p⟩ }
  obtain ⟨rank, ordered⟩ := streams_expected _ T V
  have single : ∀ i, ∀ a ∈ S.program.model.prog (wave i), a.Single C := fun i a mem => by
    refine ⟨known _ a mem, fun o amount same => ?_⟩
    obtain ⟨job, -, act⟩ := List.mem_map.mp mem
    cases job <;> cases act.trans same <;> rfl
  obtain ⟨stages, counters, prog, obeys⟩ := code_expected Group waves program g start C _ fits single ready
  have same : stages.model = T.program.model := by
    unfold Stages.model
    rw [counters, prog]
    have need : (fun o (_ : Nat) => C.expected o) = T.program.model.need := by
      funext o phase
      rw [sizes o phase]
      show max 1 _ = max 1 _
      congr 1
      refine (Finset.card_equiv wave fun i => ?_).symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    rw [need]; rfl
  exact ends_expected Group waves program g start stages T.program.plan obeys (same ▸ rings_expected _ _ rank ordered)

theorem counters_expected : CountersExpected := by
  intro ι _ S few
  let acts := Finset.univ.biUnion fun i => (S.program.model.prog i).toFinset.image Act.counter
  let C : Counters := ⟨acts.sup id + 1, fun o => 4 * o, fun o => S.program.model.need o 0⟩
  refine ⟨C, fun i a mem => ?_, fun _ _ => rfl, fun _ => rfl, fun room => ⟨fun o less => ⟨?_, ?_, ?_⟩, fun o _ o' _ other => ?_⟩⟩
  · refine Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩))
    exact List.mem_toFinset.mpr mem
  · exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  · refine max_lt (by decide) (lt_of_le_of_lt (Finset.card_le_univ _) few)
  · show 4 * o < _; omega
  · show 4 * o + 4 ≤ 4 * o' ∨ _; show _ ∨ 4 * o' + 4 ≤ 4 * o; omega

end AMDGPU.Pipeline
