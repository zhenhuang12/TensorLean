import AMDGPU.Lowering.Instr.ArriveRow
import AMDGPU.Lowering.Instr.CountBarrier
import AMDGPU.Lowering.Instr.Phase
import AMDGPU.Lowering.Instr.WarpWords

/-! One atomic operation of one lane, and the wait for it, as a step of an execution. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

/-- One word of memory changes, in the step from `before` to `after`, and nothing else in memory. -/
structure WordStep (g : Group) (space : Space) (place : Nat) (word : Word) (before after : Machine Group waves) : Prop where
  written : after.memory g space = (before.memory g space).write place word
  other : ∀ space', space' ≠ space → after.memory g space' = before.memory g space'
  groups : ∀ h, h ≠ g → after.lds h = before.lds h
  fresh : ∀ byte, before.Private g byte → after.Private g byte

theorem write_read (memory : Memory) (place : Nat) (word : Word) : (memory.write place word).read place = word :=
  read_bytes _ _ _ fun k small => by
    rw [Memory.write, ite_eq_left ⟨by omega, by omega⟩, Nat.add_sub_cancel_left]

/-- The atomic operation takes effect in one step. `dst` gets the word before it. -/
structure Atoms (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (space : Space) (place : Nat) (lane : Fin 64)
    (op : AtomicOp) (dst : Option Nat) (data compare : Word) (start m before after : Machine Group waves) : Prop where
  takes : Takes program start m before after
  step : WordStep g space place (op.eval ((before.memory g space).read place) data compare) before after
  old : ∀ register, dst = some register → ((m.wave g i).regs.vgpr register)[lane] = (before.memory g space).read place
  first : OwnSame own g start before
  last : OwnSame own g after m
  keeps : Keeps (start.wave g i).regs (m.wave g i).regs dst.toList []

/-- What the completion of the operation does. -/
structure Lands (g : Group) (i : Fin waves) (space : Space) (place : Nat) (lane : Fin 64) (op : AtomicOp) (dst : Option Nat) (data compare : Word)
    (r : Regs) (before after : Machine Group waves) : Prop where
  step : WordStep g space place (op.eval ((before.memory g space).read place) data compare) before after
  old : ∀ register, dst = some register → ((after.wave g i).regs.vgpr register)[lane] = (before.memory g space).read place
  keeps : Keeps r (after.wave g i).regs dst.toList []

/-- The second operand, which only the comparison has. -/
def AtomicOp.compared (op : AtomicOp) (r : Regs) (compare : Nat) (lane : Fin 64) : Word :=
  if op = .cmpswap then (r.vgpr compare)[lane] else 0

theorem atom_lands (Group : Type) [DecidableEq Group] (waves : Nat) {r : Regs} {space : Space} {lane : Fin 64} {place addr data compare : Nat}
    {op : AtomicOp} {dst : Option Nat} (one : ∀ other : Fin 64, r.exec[other] = decide (other = lane)) (here : wordPlace space r addr lane = place) :
    ∃ queue pending, (∀ next, (Instr.atomic op dst (wordAddress space addr) data compare).effect r next = .memory queue pending) ∧
      pending.spills = [] ∧ ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g pending result → rest.regs = r → (space = .global → ∀ b < 4, m.Current g (place + b)) →
        Lands g i space place lane op dst (r.vgpr data)[lane] (AtomicOp.compared op r compare lane) r m (m.complete g i pending rest result) := by
  obtain ⟨location, queue, located, rfl, queued, address⟩ := word_place space r addr
  have address := (address lane).trans (congrArg some here)
  have effect := fun next => atom_row_settled (Group := Group) (waves := waves) r _ location queue op dst data compare next located queued
  obtain ⟨pending, first, writes, lands⟩ := effect 0
  have always : ∀ next, (Instr.atomic op dst (wordAddress location.space addr) data compare).effect r next = .memory queue pending := fun next => by
    obtain ⟨pending', first', -⟩ := effect next
    rw [first']
    simp only [Instr.effect, located, queued] at first first' ⊢
    rw [← first', first]
  refine ⟨queue, pending, always, ?_, fun m g i rest result allowed same current => ?_⟩
  · simp only [Instr.effect, located] at first
    unfold Location.issue at first
    rw [queued] at first
    cases first
    unfold Atomic.pending
    repeat' split
    all_goals rfl
  · obtain ⟨order, perm, memory, other, groups, values, keeps⟩ := lands m g i rest result allowed fun byte write => by
      obtain ⟨space, other, on, place', found, low, high⟩ := writes _ _ write
      rw [one, decide_eq_true_eq] at on
      rw [on, address] at found
      cases found
      rw [← Nat.add_sub_cancel' low]
      exact current space.symm _ (by omega)
    have order := one_turn _ lane _ place one address order perm
    have on : r.exec[lane] = true := by rw [one, decide_eq_true rfl]
    rw [order] at memory values
    refine ⟨⟨?_, other, groups, fun _ mine => mine.complete allowed⟩, fun register same => ?_, same ▸ keeps⟩
    · rw [memory]
      simp only [List.foldl_cons, List.foldl_nil, atomTurn, address, AtomicOp.compared]
    · rw [values register same lane, on, ite_eq_left rfl, address]
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, not_false_eq_true, List.takeWhile_cons_of_neg, List.foldl_nil]

theorem performs_atom {start : Machine Group waves} {space : Space} {lane : Fin 64} {place addr data compare : Nat} {op : AtomicOp}
    {dst : Option Nat} (one : ∀ other : Fin 64, (start.wave g i).regs.exec[other] = decide (other = lane))
    (here : wordPlace space (start.wave g i).regs addr lane = place) (clean : AlwaysClean program start space place) :
    Performs program g i own [.atomic op dst (wordAddress space addr) data compare, waitAll] start fun m =>
      ∃ before after, Atoms program g i own space place lane op dst ((start.wave g i).regs.vgpr data)[lane]
        (AtomicOp.compared op (start.wave g i).regs compare lane) start m before after := by
  obtain ⟨queue, pending, always, calm, lands⟩ := atom_lands Group waves (op := op) (dst := dst) (data := data) (compare := compare) one here
  refine (Performs.memory always calm).weaken fun m _ done => ?_
  obtain ⟨at', rest, result, done⟩ := done
  obtain ⟨step, old, keeps⟩ := lands at' g i rest result done.allowed done.regs fun global b small =>
    (clean global at' done.before b small).current g
  exact ⟨at', _, ⟨done.before, done.lands, done.after⟩, step, by rw [done.kept]; exact old, done.same, done.same', by rw [done.kept]; exact keeps⟩

/-- The same in one execution: the operation takes effect at step `t`. -/
theorem comes_atom {run : Nat → Machine Group waves} {k pc stop : Nat} {space : Space} {lane : Fin 64} {place addr data compare : Nat}
    {op : AtomicOp} {dst : Option Nat} (steps : ∀ k, (run k).Step program (run (k + 1)))
    (placed : PlacedAt program pc [.atomic op dst (wordAddress space addr) data compare, waitAll] stop) (rests : Rests g i pc (run k))
    (one : ∀ other : Fin 64, ((run k).wave g i).regs.exec[other] = decide (other = lane))
    (here : wordPlace space ((run k).wave g i).regs addr lane = place) (clean : Clean run k space place) :
    Comes program g i run k pc [.atomic op dst (wordAddress space addr) data compare, waitAll] fun n => Rests g i stop (run n) ∧
      ∃ t, k < t ∧ t < n ∧ Lands g i space place lane op dst (((run k).wave g i).regs.vgpr data)[lane]
        (AtomicOp.compared op ((run k).wave g i).regs compare lane) ((run k).wave g i).regs (run t) (run (t + 1)) ∧
        ((run n).wave g i).regs = ((run (t + 1)).wave g i).regs := by
  obtain ⟨queue, pending, always, calm, lands⟩ := atom_lands Group waves (op := op) (dst := dst) (data := data) (compare := compare) one here
  refine (Comes.memory steps placed rests rfl always calm fun t rest result after allowed same =>
    lands (run t) g i rest result allowed same fun global b small => (clean global t after b small).current g).weaken
    fun n _ there => ?_
  obtain ⟨rests', t, after, before, -, -, -, landed, same⟩ := there
  exact ⟨rests', t, after, before, landed, same⟩

theorem Takes.widen {a b before after c d : Machine Group waves} (takes : Takes program b c before after) (first : a.Reachable program b)
    (last : c.Reachable program d) : Takes program a d before after :=
  ⟨first.trans takes.1, takes.2.1, takes.2.2.trans last⟩

theorem same_read {m m' : Machine Group waves} {space : Space} {place : Nat} (same : OwnSame own g m m')
    (owns : ∀ k < 4, own space (place + k)) : (m'.memory g space).read place = (m.memory g space).read place := by
  have zero := (same space _ (owns 0 (by omega))).1
  rw [Nat.add_zero] at zero
  unfold Memory.read
  rw [(same space _ (owns 3 (by omega))).1, (same space _ (owns 2 (by omega))).1, (same space _ (owns 1 (by omega))).1, zero]

/-- A word that is added 0 to stays. -/
theorem WordStep.still {space : Space} {place : Nat} {before after : Machine Group waves}
    (step : WordStep g space place ((before.memory g space).read place) before after) :
    after.lds = before.lds ∧ after.global = before.global := by
  have same : ∀ space', after.memory g space' = before.memory g space' := fun space' => by
    by_cases equal : space' = space
    · rw [equal, step.written, write_back]
    · exact step.other space' equal
  refine ⟨funext fun h => ?_, same .global⟩
  by_cases equal : h = g
  · rw [equal]
    exact same .lds
  · exact step.groups h equal

/-- So an addition of 0 keeps every byte. -/
theorem WordStep.quiet {space : Space} {place : Nat} {before after : Machine Group waves}
    (step : WordStep g space place ((before.memory g space).read place) before after) : OwnSame own g before after := by
  intro space' byte _
  refine ⟨?_, fun _ => step.fresh byte⟩
  cases space'
  · exact congrFun step.still.2 byte
  · exact congrFun (congrFun step.still.1 g) byte

theorem WordStep.place {space : Space} {place : Nat} {word : Word} {before after : Machine Group waves}
    (step : WordStep g space place word before after) :
    (after.memory g space).read place = word ∧
      ∀ byte, byte < place ∨ place + 4 ≤ byte → after.memory g space byte = before.memory g space byte := by
  rw [step.written]
  refine ⟨write_read _ _ _, fun byte away => ?_⟩
  rw [Memory.write, ite_eq_right (by omega)]

theorem mov_literal (dst : Nat) (word : Word) (r : Regs) :
    ∃ r', Run [.vop1 .mov dst (.scalar (.lit word))] r r' ∧ Writes r r' dst (fun _ => word) ∧ Keeps r r' [dst] [] := by
  have safe : CopySafe dst [.scalar (.lit word)] := fun position index found => by
    cases position with
    | zero => cases found
    | succ => cases found
  obtain ⟨r', run, writes, keeps, -⟩ := mov_expected dst [.scalar (.lit word)] r safe
  have first := writes 0 (.scalar (.lit word)) rfl
  rw [Nat.add_zero] at first
  exact ⟨r', run, first, keeps⟩

theorem mov_scalar (dst src : Nat) (r : Regs) :
    ∃ r', Run [.vop1 .mov dst (.scalar (.reg src))] r r' ∧ Writes r r' dst (fun _ => r.sgpr src) ∧ Keeps r r' [dst] [] := by
  have safe : CopySafe dst [.scalar (.reg src)] := fun position index found => by
    cases position with
    | zero => cases found
    | succ => cases found
  obtain ⟨r', run, writes, keeps, -⟩ := mov_expected dst [.scalar (.reg src)] r safe
  have first := writes 0 (.scalar (.reg src)) rfl
  rw [Nat.add_zero] at first
  exact ⟨r', run, first, keeps⟩

theorem smov_step (dst : Nat) (src : SSrc) (r : Regs) :
    ∃ r', Run [.smov dst src] r r' ∧ r'.sgpr dst = r.ssrc src ∧ Keeps r r' [] [dst] := by
  refine ⟨_, run_single fun _ => rfl, ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · simp
  · simp only [List.mem_singleton] at outside
    simp [outside]

theorem lane_step (dst src : Nat) (r : Regs) (lane : Fin 64) (one : ∀ other : Fin 64, r.exec[other] = decide (other = lane)) :
    ∃ r', Run [.readfirstlane dst src] r r' ∧ r'.sgpr dst = (r.vgpr src)[lane] ∧ Keeps r r' [] [dst] := by
  refine ⟨_, run_single fun next => read_only r dst src next lane one, ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · simp
  · simp only [List.mem_singleton] at outside
    simp [outside]

theorem scalar_select (dst : Nat) (a b : SSrc) (r : Regs) :
    ∃ r', Run [.scselect32 dst a b] r r' ∧ r'.sgpr dst = (if r.scc then r.ssrc a else r.ssrc b) ∧ Keeps r r' [] [dst] := by
  refine ⟨_, run_single fun _ => rfl, ?_, fun _ _ => rfl, fun index outside => ?_⟩
  · simp
  · simp only [List.mem_singleton] at outside
    simp [outside]

theorem scalar_compare (op : SCmp) (a b : SSrc) (r : Regs) :
    ∃ r', Run [.scmp op a b] r r' ∧ r'.scc = op.eval (r.ssrc a) (r.ssrc b) ∧ Keeps r r' [] [] :=
  ⟨_, run_single fun _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem ult_nat (a b : Word) : a.ult b = true ↔ a.toNat < b.toNat := by rw [BitVec.ult, decide_eq_true_eq]

/-- Only this lane is active. Kept as one fact, since the bound check of an index looks through all equations in the context. -/
structure Single (r : Regs) (lane : Fin 64) : Prop where
  one : ∀ other : Fin 64, r.exec[other] = decide (other = lane)

theorem Single.keep {r r' : Regs} {lane : Fin 64} {vregs sregs : List Nat} (single : Single r lane) (keeps : Keeps r r' vregs sregs)
    (below : ∀ index ∈ sregs, index < execReg) : Single r' lane :=
  ⟨fun other => by rw [keeps.sameExec below]; exact single.one other⟩

theorem Single.writes {r r' : Regs} {lane : Fin 64} {dst : Nat} {value : Fin 64 → Word} (single : Single r lane)
    (writes : Writes r r' dst value) : (r'.vgpr dst)[lane] = value lane := by
  rw [writes lane, single.one, decide_eq_true rfl, ite_eq_left rfl]

theorem Keeps.lane {r r' : Regs} {vregs sregs : List Nat} (keeps : Keeps r r' vregs sregs) (register : Nat) (outside : register ∉ vregs)
    (lane : Fin 64) : (r'.vgpr register)[lane] = (r.vgpr register)[lane] := by rw [keeps.1 register outside]

theorem PlacedAt.rises {code : List Instr} {pc stop : Nat} (placed : PlacedAt program pc code stop) : pc ≤ stop := by
  induction placed with
  | nil => exact le_rfl
  | cons _ _ ih => omega

theorem PlacedAt.same_stop {code : List Instr} {pc stop stop' : Nat} (left : PlacedAt program pc code stop) (right : PlacedAt program pc code stop') :
    stop = stop' := by
  induction left with
  | nil => cases right; rfl
  | cons fetch _ ih =>
    cases right with
    | cons fetch' right =>
      cases fetch.symm.trans fetch'
      exact ih right

/-- The wave runs, and is at an address up to `high`, until `goal` holds at some step. In a fair run that step comes if `ends` holds. -/
structure Goes (program : Program) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (from' high : Nat) (ends : Prop)
    (goal : Nat → Prop) : Prop where
  safe : ∀ n, from' ≤ n → (∃ k, from' ≤ k ∧ k ≤ n ∧ goal k) ∨ ((run n).wave g i).status = .running ∧ ((run n).wave g i).pc ≤ high
  fair : Machine.Fair program run → ends → ∃ k, from' ≤ k ∧ goal k

theorem inside_low {pc stop : Nat} {code : List Instr} {w : Wave} (placed : PlacedAt program pc code stop) (inside : Inside program pc code w) :
    w.status = .running ∧ w.pc ≤ stop := by
  obtain ⟨running, passed, ⟨rest, rfl⟩, here⟩ := inside
  obtain ⟨middle, first, second⟩ := placed.split
  cases first.same_stop here
  exact ⟨running, second.rises⟩

theorem Comes.goes {run : Nat → Machine Group waves} {from' pc stop : Nat} {code : List Instr} {ends : Prop} {goal : Nat → Prop}
    (comes : Comes program g i run from' pc code goal) (placed : PlacedAt program pc code stop) : Goes program g i run from' stop ends goal :=
  ⟨fun n later => (comes.safe n later).imp_right (inside_low placed), fun fair _ => comes.fair fair⟩

theorem Goes.here {run : Nat → Machine Group waves} {from' high : Nat} {ends : Prop} {goal : Nat → Prop} (holds : goal from') :
    Goes program g i run from' high ends goal :=
  ⟨fun _ later => .inl ⟨from', le_rfl, later, holds⟩, fun _ _ => ⟨from', le_rfl, holds⟩⟩

theorem Goes.append {run : Nat → Machine Group waves} {from' high high' : Nat} {ends : Prop} {between goal : Nat → Prop}
    (left : Goes program g i run from' high ends between) (more : high ≤ high')
    (right : ∀ k, from' ≤ k → between k → Goes program g i run k high' ends goal) : Goes program g i run from' high' ends goal := by
  refine ⟨fun n later => ?_, fun fair done => ?_⟩
  · rcases left.safe n later with ⟨k, after, before, holds⟩ | ⟨running, low⟩
    · exact ((right k after holds).safe n before).imp_left fun ⟨k', after', before', holds'⟩ => ⟨k', after.trans after', before', holds'⟩
    · exact .inr ⟨running, low.trans more⟩
  · obtain ⟨k, after, holds⟩ := left.fair fair done
    obtain ⟨k', after', holds'⟩ := (right k after holds).fair fair done
    exact ⟨k', after.trans after', holds'⟩

theorem Goes.weaken {run : Nat → Machine Group waves} {from' high high' : Nat} {ends ends' : Prop} {goal goal' : Nat → Prop}
    (goes : Goes program g i run from' high ends goal) (weaker : ∀ k, from' ≤ k → goal k → goal' k) (more : ends' → ends := by exact id)
    (most : high ≤ high' := by exact le_rfl) : Goes program g i run from' high' ends' goal' :=
  ⟨fun n later => (goes.safe n later).imp (fun ⟨k, after, before, holds⟩ => ⟨k, after, before, weaker k after holds⟩) fun low =>
      ⟨low.1, low.2.trans most⟩,
    fun fair done => let ⟨k, after, holds⟩ := goes.fair fair (more done); ⟨k, after, weaker k after holds⟩⟩

/-- A row in one execution. Nobody else writes the bytes of `own` from step `from'` on. -/
theorem Performs.goes {run : Nat → Machine Group waves} {from' pc stop : Nat} {code : List Instr} {ends : Prop}
    {post : Machine Group waves → Prop} (performs : Performs program g i own code (run from') post)
    (plain : ∀ instr ∈ code, instr.Plain) (steps : ∀ k, (run k).Step program (run (k + 1)))
    (same : ∀ k, from' ≤ k → (run (k + 1)).wave g i = (run k).wave g i → OwnSame own g (run k) (run (k + 1)))
    (placed : PlacedAt program pc code stop) (rests : Rests g i pc (run from')) (fresh : Fresh own g (run from')) :
    Goes program g i run from' stop ends fun n => Rests g i stop (run n) ∧ ∃ mid, (run from').Reachable program mid ∧ mid.Reachable program (run n) ∧
      (run n).wave g i = mid.wave g i ∧ OwnSame own g mid (run n) ∧ post mid := by
  have reaches := performs pc stop placed rests fresh
  have awake := awake_expected program g i own (run from') code pc stop placed rests plain
  have finish : ∀ n, Among program g i own (run from') code.length (run n) → Rests g i stop (run n) ∧ ∃ mid, (run from').Reachable program mid ∧
      mid.Reachable program (run n) ∧ (run n).wave g i = mid.wave g i ∧ OwnSame own g mid (run n) ∧ post mid := fun n here => by
    obtain ⟨mid, first, second, rests', holds⟩ := reaches.passes _ _ here le_rfl
    rw [Nat.sub_self] at second
    obtain ⟨wave, kept⟩ := second.quiet rfl rests'.running rests'.idle
    exact ⟨⟨by rw [wave]; exact rests'.running, by rw [wave]; exact rests'.pc, by rw [wave]; exact rests'.idle⟩, mid, first.reachable,
      second.reachable, wave, kept, holds⟩
  refine ⟨fun n later => ?_, fun fair _ => ?_⟩
  · suffices inside : (∃ k, from' ≤ k ∧ k ≤ n ∧ Among program g i own (run from') code.length (run k)) ∨
        ∃ issued < code.length, Among program g i own (run from') issued (run n) from by
      rcases inside with ⟨k, after, before, here⟩ | ⟨issued, few, here⟩
      · exact .inl ⟨k, after, before, finish k here⟩
      · exact .inr ⟨awake _ _ here few, let ⟨_, _, _, _, ahead⟩ := Among.ahead placed rests plain here (by omega); ahead.rises⟩
    induction n, later using Nat.le_induction with
    | base =>
      rcases Nat.eq_zero_or_pos code.length with zero | some_
      · exact .inl ⟨from', le_rfl, le_rfl, by rw [zero]; exact .start⟩
      · exact .inr ⟨0, some_, .start⟩
    | succ n later step =>
      rcases step with ⟨k, after, before, here⟩ | ⟨issued, few, here⟩
      · exact .inl ⟨k, after, by omega, here⟩
      · rcases among_complete_expected program g i own _ _ _ _ here (steps n) (same n later) with next | next
        · exact .inr ⟨issued, few, next⟩
        · by_cases last : issued + 1 = code.length
          · exact .inl ⟨n + 1, by omega, le_rfl, last ▸ next⟩
          · exact .inr ⟨issued + 1, by omega, next⟩
  · obtain ⟨n, mid, later, first, second, -, -, -⟩ := fair_reaches_expected program g i own run from' _ stop post ⟨steps, same, fair⟩ awake reaches
    exact ⟨n, by omega, finish n (by simpa using first.trans second)⟩

theorem run_reachable {run : Nat → Machine Group waves} (steps : ∀ k, (run k).Step program (run (k + 1))) {a b : Nat} (before : a ≤ b) :
    (run a).Reachable program (run b) := by
  induction b, before using Nat.le_induction with
  | base => exact .start
  | succ b _ step => exact step.step (steps b)

/-- The branch that closes a loop. -/
theorem Goes.branch {run : Nat → Machine Group waves} {k branch size : Nat} {offset : Int} {ends : Prop}
    (steps : ∀ k, (run k).Step program (run (k + 1))) (fetch : program branch = some (.cbranch .scc1 offset, size)) (rests : Rests g i branch (run k)) :
    Goes program g i run k (branch + size) ends fun n => k < n ∧
      Rests g i (if ((run k).wave g i).regs.scc then ((branch + size : Nat) + offset).toNat else branch + size) (run n) ∧
      ((run n).wave g i).regs = ((run k).wave g i).regs := by
  let w := (run k).wave g i
  have fetch' : program w.pc = some (.cbranch .scc1 offset, size) := by rw [rests.pc]; exact fetch
  have effect : (Instr.cbranch .scc1 offset).effect w.regs (w.pc + size) =
      .regs [] (if w.regs.scc then ((branch + size : Nat) + offset).toNat else branch + size) := by
    rw [rests.pc]
    simp only [Instr.effect, Cond.eval]
    rfl
  refine (Comes.issue (w := w) steps fetch rfl rests.running rests.pc rests.idle (.regs rests.running fetch' effect) fun next issue => ?_).weaken
    (fun n _ there => ?_) |>.goes (.cons fetch (.nil _))
  · cases issue with
    | regs _ fetch'' effect' =>
      cases fetch'.symm.trans fetch''
      cases effect.symm.trans effect'
      rfl
    | memory _ fetch'' effect' | wait _ fetch'' effect' | barrier _ fetch'' effect' | exit _ fetch'' effect' =>
      cases fetch'.symm.trans fetch''
      cases effect.symm.trans effect'
  · obtain ⟨later, same⟩ := there
    exact ⟨later, ⟨by rw [same]; exact rests.running, by rw [same], by rw [same]; exact rests.idle⟩, by rw [same]; rfl⟩

/-- A loop. Each turn ends the loop, or comes back to the top if it began before the time from which on `late` holds. -/
theorem Goes.loop {run : Nat → Machine Group waves} {from' high : Nat} {state goal late : Nat → Prop}
    (turn : ∀ k, from' ≤ k → state k → Goes program g i run k high True fun n => k < n ∧ (goal n ∨ state n ∧ ¬late k)) (first : state from') :
    Goes program g i run from' high (∃ reached, ∀ k, reached ≤ k → late k) goal := by
  constructor
  · suffices all : ∀ left n k, from' ≤ k → state k → k ≤ n → n - k ≤ left →
        (∃ k, from' ≤ k ∧ k ≤ n ∧ goal k) ∨ ((run n).wave g i).status = .running ∧ ((run n).wave g i).pc ≤ high from fun n later => all _ n from' le_rfl first later le_rfl
    intro left
    induction left with
    | zero =>
      intro n k after here before few
      rcases (turn k after here).safe n before with ⟨k', _, before', later, _⟩ | running
      · omega
      · exact .inr running
    | succ left ih =>
      intro n k after here before few
      rcases (turn k after here).safe n before with ⟨k', _, before', later, holds | ⟨again, -⟩⟩ | running
      · exact .inl ⟨k', by omega, before', holds⟩
      · exact ih n k' (by omega) again before' (by omega)
      · exact .inr running
  · rintro fair ⟨reached, always⟩
    suffices all : ∀ left k, from' ≤ k → state k → reached - k ≤ left → ∃ k, from' ≤ k ∧ goal k from all _ from' le_rfl first le_rfl
    intro left
    induction left with
    | zero =>
      intro k after here few
      obtain ⟨n, _, later, holds | ⟨-, early⟩⟩ := (turn k after here).fair fair trivial
      · exact ⟨n, by omega, holds⟩
      · exact absurd (always k (by omega)) early
    | succ left ih =>
      intro k after here few
      obtain ⟨n, _, later, holds | ⟨again, -⟩⟩ := (turn k after here).fair fair trivial
      · exact ⟨n, by omega, holds⟩
      · exact ih n (by omega) again (by omega)

end AMDGPU.Lowering.Rows
