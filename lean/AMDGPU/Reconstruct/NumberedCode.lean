import AMDGPU.Reconstruct.NumberedCodeSpec
import AMDGPU.Reconstruct.OneLane

/-! Proofs for the code of a barrier without a thread count. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop} {c : WarpRegs} {warps warp : Nat} {lane : Fin 64} {start : Machine Group waves}

theorem Grows.reach (grows : Grows c program g warps start) {a b : Machine Group waves} (first : start.Reachable program a)
    (steps : a.Reachable program b) {other : Nat} (inside : other < warps) : c.word a g other ≤ c.word b g other := by
  induction steps with
  | start => exact Nat.le_refl _
  | step before step ih => exact ih.trans (grows _ _ (first.trans before) step other inside)

theorem WarpRegs.Acts.keep {r r' : Regs} {vregs sregs : List Nat} (acts : c.Acts r lane) (keeps : Keeps r r' vregs sregs)
    (blank : c.blank ∉ vregs) (below : ∀ index ∈ sregs, index < execReg) : c.Acts r' lane :=
  ⟨fun other => by rw [keeps.sameExec below]; exact acts.one other, by rw [keeps.1 _ blank]; exact acts.blank⟩

/-- The address register holds the place of the word of a warp. -/
theorem aimed {other : Nat} (r : Regs) (bound : c.place other + 4 ≤ 2 ^ 32) (acts : c.Acts r lane) :
    ∃ r', Run (c.aim other) r r' ∧ wordPlace .lds r' c.addr lane = c.place other ∧ Keeps r r' [c.addr] [] := by
  obtain ⟨r', run, writes, keeps⟩ := mov_literal c.addr (BitVec.ofNat 32 (c.place other)) r
  refine ⟨r', run, ?_, keeps⟩
  change ((r'.vgpr c.addr)[lane]).toNat = _
  rw [writes lane, acts.one, decide_eq_true rfl, ite_eq_left rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- A look at the word of a warp: memory stays in the step that reads it. -/
structure Looked (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (c : WarpRegs) (dst other : Nat)
    (start m before after : Machine Group waves) : Prop where
  takes : Takes program start m before after
  lds : after.lds = before.lds
  global : after.global = before.global
  value : ((m.wave g i).regs.sgpr dst).toNat = c.word before g other
  first : OwnSame own g start before
  last : OwnSame own g start m
  keeps : Keeps (start.wave g i).regs (m.wave g i).regs [c.value, c.addr] [dst]

theorem looks (apart : c.Apart) {dst other : Nat} (bound : c.place other + 4 ≤ 2 ^ 32)
    (acts : c.Acts (start.wave g i).regs lane) :
    Performs program g i own (c.look dst other) start fun m => ∃ before after, Looked program g i own c dst other start m before after := by
  obtain ⟨r₁, run₁, here, keeps₁⟩ := aimed (start.wave g i).regs bound acts
  refine (Performs.run run₁).append fun m₁ _ after₁ => ?_
  rw [← after₁.regs] at here keeps₁
  have acts₁ := acts.keep keeps₁ (by simp [apart.addr.symm]) (by simp)
  refine (performs_atom (space := .lds) (data := c.blank) (compare := 0) (op := .add) (dst := some c.value) acts₁.one here).append
    fun m₂ _ done => ?_
  obtain ⟨before, after, atoms⟩ := done
  have acts₂ := acts₁.keep atoms.keeps (by simp [apart.value.symm]) (by simp)
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := lane_step dst c.value (m₂.wave g i).regs lane acts₂.one
  refine (Performs.run run₃).weaken fun m _ after₃ => ?_
  rw [← after₃.regs] at value₃ keeps₃
  have step := atoms.step
  rw [acts₁.blank, show AtomicOp.add.eval ((before.memory g .lds).read (c.place other)) 0 _ =
    (before.memory g .lds).read (c.place other) from BitVec.add_zero _] at step
  obtain ⟨lds, global⟩ := step.still
  have same : OwnSame own g before after := fun space byte _ => by
    cases space
    · exact congrFun global byte
    · exact congrFun (congrFun lds g) byte
  refine ⟨before, after, atoms.takes.widen after₁.reached after₃.reached, lds, global, ?_, after₁.same.trans atoms.first,
    (((after₁.same.trans atoms.first).trans same).trans atoms.last).trans after₃.same, ?_⟩
  · rw [value₃, atoms.old _ rfl]
    rfl
  · exact ((keeps₁.append atoms.keeps).append keeps₃).mono (by intro x; simp; tauto) (by intro x; simp)

/-- After the looks at the warps in `done`: none of their words is below `mine`, or there was a step at which some word was. -/
structure Scanned (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (c : WarpRegs) (warps warp : Nat)
    (start : Machine Group waves) (done : List Nat) (m : Machine Group waves) : Prop where
  same : OwnSame own g start m
  keeps : Keeps (start.wave g i).regs (m.wave g i).regs [c.value, c.addr] [c.mine, c.low, c.s]
  mine : ((m.wave g i).regs.sgpr c.mine).toNat = c.word start g warp
  low : ((m.wave g i).regs.sgpr c.low = (m.wave g i).regs.sgpr c.mine ∧ ∀ other ∈ done, c.word start g warp ≤ c.word m g other) ∨
    ((m.wave g i).regs.sgpr c.low).toNat < c.word start g warp ∧ ∃ before after, Takes program start m before after ∧
      after.lds = before.lds ∧ after.global = before.global ∧ c.word before g warp = c.word start g warp ∧
      ∃ other < warps, c.word before g other < c.word start g warp

theorem scans (apart : c.Apart) (bound : c.place warps ≤ 2 ^ 32) (owns : Owns own .lds (c.place warp))
    (acts : c.Acts (start.wave g i).regs lane) (grows : Grows c program g warps start) {from' : Machine Group waves}
    (reached : start.Reachable program from') (holds : Scanned program g i own c warps warp start [] from') :
    Performs program g i own (c.scan warps) from' (Scanned program g i own c warps warp start (List.range warps)) := by
  refine Performs.each _ _ (Scanned program g i own c warps warp start) from' holds fun done other rest split m later scanned => ?_
  have inside : other < warps := List.mem_range.mp (split ▸ by simp)
  have within : c.place other + 4 ≤ 2 ^ 32 := by unfold WarpRegs.place at *; omega
  have below : ∀ index ∈ [c.mine, c.low, c.s], index < execReg := by simp [apart.mine, apart.low, apart.s]
  have acts' := acts.keep scanned.keeps (by simp [apart.value.symm, apart.addr.symm]) below
  refine (looks apart within acts').append fun m₁ steps₁ looked => ?_
  obtain ⟨before, after, looked⟩ := looked
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := scalar_step .minU32 c.low (.reg c.low) (.reg c.s) (m₁.wave g i).regs
  refine (Performs.run run₂).weaken fun m₂ steps₂ after₂ => ?_
  rw [← after₂.regs] at value₂ keeps₂
  have low₁ : (m₁.wave g i).regs.sgpr c.low = (m.wave g i).regs.sgpr c.low := looked.keeps.2 _ (by simp [apart.lowS])
  have mine₁ : (m₁.wave g i).regs.sgpr c.mine = (m.wave g i).regs.sgpr c.mine := looked.keeps.2 _ (by simp [apart.mineS])
  have mine₂ : (m₂.wave g i).regs.sgpr c.mine = (m.wave g i).regs.sgpr c.mine := (keeps₂.2 _ (by simp [apart.mineLow])).trans mine₁
  have low₂ : (m₂.wave g i).regs.sgpr c.low =
      if ((m.wave g i).regs.sgpr c.low).toNat < c.word before g other then (m.wave g i).regs.sgpr c.low
      else (m₁.wave g i).regs.sgpr c.s := by
    rw [value₂]
    change (if ((m₁.wave g i).regs.sgpr c.low).ult ((m₁.wave g i).regs.sgpr c.s) then (m₁.wave g i).regs.sgpr c.low else _) = _
    simp only [ult_nat, looked.value, low₁]
    rfl
  have sum := reached.trans later
  have to₂ : m₁.Reachable program m₂ := steps₂
  refine ⟨(scanned.same.trans looked.last).trans after₂.same, ?_, by rw [mine₂]; exact scanned.mine, ?_⟩
  · exact ((scanned.keeps.append looked.keeps).append keeps₂).mono (by intro x; simp; tauto) (by intro x; simp; tauto)
  · rcases scanned.low with ⟨equal, all⟩ | ⟨less, first, last, takes, rest⟩
    · by_cases smaller : c.word before g other < c.word start g warp
      · right
        have not : ¬((m.wave g i).regs.sgpr c.low).toNat < c.word before g other := by rw [equal, scanned.mine]; omega
        rw [low₂, ite_eq_right not, looked.value]
        refine ⟨smaller, before, after, looked.takes.widen sum after₂.reached, looked.lds, looked.global, ?_, other, inside, smaller⟩
        exact congrArg BitVec.toNat (same_read (space := .lds) (scanned.same.trans looked.first) owns)
      · left
        have value : (m₁.wave g i).regs.sgpr c.s = (m.wave g i).regs.sgpr c.mine ∨
            ((m.wave g i).regs.sgpr c.low).toNat < c.word before g other := by
          rw [equal, scanned.mine]
          rcases Nat.lt_or_ge (c.word start g warp) (c.word before g other) with more | less
          · exact .inr more
          · exact .inl (BitVec.eq_of_toNat_eq (by rw [looked.value, scanned.mine]; omega))
        refine ⟨?_, fun found member => ?_⟩
        · rw [low₂, mine₂]
          split_ifs with more
          · exact equal
          · exact value.resolve_right more
        · rcases List.mem_append.mp member with old | new
          · have small : found < warps := List.mem_range.mp (split ▸ by simp [old])
            exact (all found old).trans (grows.reach sum (steps₁.trans to₂) small)
          · cases List.mem_singleton.mp new
            have := grows.reach (sum.trans looked.takes.1) (((Machine.Reachable.start).step looked.takes.2.1).trans (looked.takes.2.2.trans to₂)) inside
            omega
    · right
      refine ⟨?_, first, last, takes.widen .start (steps₁.trans to₂), rest⟩
      rw [low₂]
      split_ifs with more
      · exact less
      · rw [looked.value]
        omega

theorem arriveWord_eq (words : Nat → Nat) : arriveWord warps words warp = if ∃ other < warps, words other < words warp then words warp
    else words warp + 1 := by
  unfold arriveWord
  by_cases some_ : ∃ other < warps, words other < words warp
  · rw [ite_eq_left some_, ite_eq_right]
    obtain ⟨other, inside, less⟩ := some_
    exact fun all => absurd (all other inside) (Nat.not_le.mpr less)
  · rw [ite_eq_right some_, ite_eq_left]
    exact fun other inside => Nat.not_lt.mp fun less => some_ ⟨other, inside, less⟩

theorem WordStep.word_after {word : Word} {before after : Machine Group waves}
    (step : WordStep g .lds (c.place warp) word before after) : c.word after g warp = word.toNat :=
  congrArg BitVec.toNat step.place.1

/-- The registers before the atomic operation of an arrival. -/
theorem counts (apart : c.Apart) (bound : c.place warp + 4 ≤ 2 ^ 32) (r : Regs) (acts : c.Acts r lane) :
    ∃ r', Run ([.scmp .ltU32 (.reg c.low) (.reg c.mine), .scselect32 c.s (.lit 0) (.lit 1), .sop2 .addU32 c.mine (.reg c.mine) (.reg c.s),
        .vop1 .mov c.value (.scalar (.reg c.s))] ++ c.aim warp) r r' ∧
      let more : Word := if (r.sgpr c.low).toNat < (r.sgpr c.mine).toNat then 0 else 1
      r'.sgpr c.mine = r.sgpr c.mine + more ∧ (r'.vgpr c.value)[lane] = more ∧ wordPlace .lds r' c.addr lane = c.place warp ∧
      (∀ other : Fin 64, r'.exec[other] = decide (other = lane)) ∧ Keeps r r' [c.value, c.addr] [c.mine, c.low, c.s] := by
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := scalar_compare .ltU32 (.reg c.low) (.reg c.mine) r
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := scalar_select c.s (.lit 0) (.lit 1) r₁
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := scalar_step .addU32 c.mine (.reg c.mine) (.reg c.s) r₂
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := mov_scalar c.value c.s r₃
  have below : ∀ index ∈ [c.mine, c.low, c.s], index < execReg := by simp [apart.mine, apart.low, apart.s]
  have keeps : Keeps r r₄ [c.value, c.addr] [c.mine, c.low, c.s] :=
    (((keeps₁.append keeps₂).append keeps₃).append keeps₄).mono (by intro x; simp; tauto) (by intro x; simp; tauto)
  have acts₄ := acts.keep keeps (by simp [apart.value.symm, apart.addr.symm]) below
  obtain ⟨r₅, run₅, here, keeps₅⟩ := aimed r₄ bound acts₄
  have acts₅ := acts₄.keep keeps₅ (by simp [apart.addr.symm]) (by simp)
  refine ⟨r₅, (((run₁.append run₂).append run₃).append run₄).append run₅, ?_⟩
  have more : r₂.sgpr c.s = if (r.sgpr c.low).toNat < (r.sgpr c.mine).toNat then 0 else 1 := by
    rw [value₂, value₁]
    change (if (r.sgpr c.low).ult (r.sgpr c.mine) then (0 : Word) else 1) = _
    simp only [ult_nat]
  have exec₃ : r₃.exec[lane] = true := by
    rw [(((keeps₁.append keeps₂).append keeps₃).sameExec (by simp [apart.mine, apart.s])), acts.one, decide_eq_true rfl]
  refine ⟨?_, ?_, here, acts₅.one, (keeps.append keeps₅).mono (by intro x; simp) (by intro x; simp)⟩
  · rw [keeps₅.2 _ (by simp), keeps₄.2 _ (by simp), value₃]
    change r₂.sgpr c.mine + r₂.sgpr c.s = _
    rw [more, keeps₂.2 _ (by simp [apart.mineS]), keeps₁.2 _ (by simp)]
  · rw [keeps₅.1 _ (by simp [apart.words]), value₄ lane, exec₃, ite_eq_left rfl, keeps₃.2 _ (by simp [apart.mineS.symm]), more]

theorem arrive_code_expected : ArriveCodeExpected Group waves := by
  intro program g i own start c warps warp lane apart inside bound owns acts grows small
  have within : c.place warp + 4 ≤ 2 ^ 32 := by unfold WarpRegs.place at *; omega
  refine (looks apart within acts).append fun m₁ steps₁ looked => ?_
  obtain ⟨before₁, after₁, looked⟩ := looked
  obtain ⟨r₂, run₂, value₂, keeps₂⟩ := smov_step c.low (.reg c.mine) (m₁.wave g i).regs
  refine (Performs.run run₂).append fun m₂ steps₂ after₂ => ?_
  rw [← after₂.regs] at value₂ keeps₂
  have mine₂ : (m₂.wave g i).regs.sgpr c.mine = (m₁.wave g i).regs.sgpr c.mine := keeps₂.2 _ (by simp [apart.mineLow])
  have own₁ : c.word before₁ g warp = c.word start g warp := congrArg BitVec.toNat (same_read (space := .lds) looked.first owns)
  have reached₂ := steps₁.trans steps₂
  have begin' : Scanned program g i own c warps warp start [] m₂ :=
    ⟨looked.last.trans after₂.same, (looked.keeps.append keeps₂).mono (by intro x; simp) (by intro x; simp; tauto),
      by rw [mine₂, looked.value, own₁], .inl ⟨by rw [value₂, mine₂]; rfl, by simp⟩⟩
  refine (scans apart bound owns acts grows reached₂ begin').append fun m₃ steps₃ scanned => ?_
  have below : ∀ index ∈ [c.mine, c.low, c.s], index < execReg := by simp [apart.mine, apart.low, apart.s]
  have acts₃ := acts.keep scanned.keeps (by simp [apart.value.symm, apart.addr.symm]) below
  obtain ⟨r₄, run₄, mine₄, value₄, here, one, keeps₄⟩ := counts (warp := warp) apart within (m₃.wave g i).regs acts₃
  have split : c.count warp = ([.scmp .ltU32 (.reg c.low) (.reg c.mine), .scselect32 c.s (.lit 0) (.lit 1),
      .sop2 .addU32 c.mine (.reg c.mine) (.reg c.s), .vop1 .mov c.value (.scalar (.reg c.s))] ++ c.aim warp) ++
      [.atomic .add none (wordAddress .lds c.addr) c.value 0, waitAll] := by
    simp [WarpRegs.count, WarpRegs.aim, wordAddress]
  rw [split]
  refine (Performs.run run₄).append fun m₄ steps₄ after₄ => ?_
  rw [← after₄.regs] at mine₄ value₄ here one keeps₄
  refine (performs_atom one here).weaken fun m steps₅ done => ?_
  obtain ⟨before, after, atoms⟩ := done
  have reached₃ := reached₂.trans steps₃
  have start₅ : OwnSame own g start before := (scanned.same.trans after₄.same).trans atoms.first
  have old : c.word before g warp = c.word start g warp := congrArg BitVec.toNat (same_read (space := .lds) start₅ owns)
  have step := atoms.step
  rw [value₄] at step
  have mine : (m.wave g i).regs.sgpr c.mine = (m₄.wave g i).regs.sgpr c.mine := atoms.keeps.2 _ (by simp)
  have keeps := ((scanned.keeps.append keeps₄).append atoms.keeps).mono (v' := [c.value, c.addr]) (s' := [c.mine, c.low, c.s])
    (by intro x; simp; tauto) (by intro x; simp; tauto)
  have last : c.word m g warp = c.word after g warp := congrArg BitVec.toNat (same_read (space := .lds) atoms.last owns)
  rcases scanned.low with ⟨equal, all⟩ | ⟨less, first, later, takes, lds, global, own', some_⟩
  · have not : ¬((m₃.wave g i).regs.sgpr c.low).toNat < ((m₃.wave g i).regs.sgpr c.mine).toNat := by rw [equal]; omega
    simp only [ite_eq_right not] at step mine₄
    have new : c.word after g warp = c.word start g warp + 1 := by
      rw [step.word_after]
      change (((before.lds g).read (c.place warp)) + 1).toNat = _
      rw [BitVec.toNat_add]
      change (c.word before g warp + 1) % 2 ^ 32 = _
      rw [old, Nat.mod_eq_of_lt small]
    refine ⟨before, after, atoms.takes.widen (reached₃.trans steps₄) .start, old, ?_, step.place.2, step.groups, ?_, last, ?_, keeps⟩
    · rw [arriveWord_eq, ite_eq_right, new, old]
      rintro ⟨other, small', less⟩
      have := all other (List.mem_range.mpr small')
      have := grows.reach reached₃ (steps₄.trans atoms.takes.1) small'
      omega
    · exact step.other .global (by decide)
    · rw [mine, mine₄, new, BitVec.toNat_add, scanned.mine]
      exact Nat.mod_eq_of_lt small
  · rw [← scanned.mine] at less
    simp only [ite_eq_left less] at step mine₄
    have same : c.word after g warp = c.word start g warp := by
      rw [step.word_after]
      exact (congrArg BitVec.toNat (BitVec.add_zero _)).trans old
    have later' : c.word later g warp = c.word start g warp := by
      have : c.word later g warp = c.word first g warp := by unfold WarpRegs.word; rw [lds]
      rw [this, own']
    refine ⟨first, later, takes.widen .start (steps₄.trans steps₅), own', ?_, fun byte _ => by rw [lds], fun h _ => by rw [lds], global,
      ?_, ?_, keeps⟩
    · rw [arriveWord_eq, ite_eq_left (by rw [own']; exact some_), later', own']
    · rw [last, same, later']
    · rw [mine, mine₄, later', ← scanned.mine]
      exact congrArg BitVec.toNat (BitVec.add_zero _)

theorem leave_code_expected : LeaveCodeExpected Group waves := by
  intro program g i own start c warps warp lane apart inside bound acts
  have within : c.place warp + 4 ≤ 2 ^ 32 := by unfold WarpRegs.place at *; omega
  obtain ⟨r₁, run₁, value₁, keeps₁⟩ := mov_literal c.value (-1) (start.wave g i).regs
  have acts₁ := acts.keep keeps₁ (by simp [apart.value.symm]) (by simp)
  obtain ⟨r₂, run₂, here, keeps₂⟩ := aimed r₁ within acts₁
  have acts₂ := acts₁.keep keeps₂ (by simp [apart.addr.symm]) (by simp)
  have value : (r₂.vgpr c.value)[lane] = (-1 : Word) := by
    rw [keeps₂.1 _ (by simp [apart.words]), value₁ lane, acts.one, decide_eq_true rfl, ite_eq_left rfl]
  refine (Performs.run (run₁.append run₂)).append fun m₁ steps₁ after₁ => ?_
  rw [← after₁.regs] at here acts₂ value
  refine (performs_atom (space := .lds) acts₂.one here).weaken fun m _ done => ?_
  obtain ⟨before, after, atoms⟩ := done
  have step := atoms.step
  refine ⟨before, after, atoms.takes.widen steps₁ .start, ?_, step.place.2, step.groups, step.other .global (by decide)⟩
  rw [step.word_after, value]
  change (((before.lds g).read (c.place warp)) ||| BitVec.allOnes 32).toNat = _
  rw [BitVec.or_allOnes]
  rfl

theorem waits_rise : ∀ (rest : List Nat) (pc stop : Nat), c.Waits program rest pc stop → pc ≤ stop
  | [], _, _, rfl => le_rfl
  | _ :: rest, _, _, ⟨_, _, _, _, aim, turn, _, _, later⟩ => by
    have := waits_rise rest _ _ later
    have := aim.rises
    have := turn.rises
    omega

theorem waits {run : Nat → Machine Group waves} {ticket : Nat} (apart : c.Apart) (bound : c.place warps ≤ 2 ^ 32)
    (steps : ∀ k, (run k).Step program (run (k + 1))) {origin : Nat}
    (rises : ∀ k, origin ≤ k → ∀ other < warps, c.word (run k) g other ≤ c.word (run (k + 1)) g other) :
    ∀ (rest : List Nat), (∀ other ∈ rest, other < warps) → ∀ (from' pc stop : Nat), origin ≤ from' → c.Waits program rest pc stop →
      Rests g i pc (run from') → c.Acts ((run from').wave g i).regs lane → (((run from').wave g i).regs.sgpr c.mine).toNat = ticket →
      Goes program g i run from' stop (∃ reached, ∀ n, reached ≤ n → ∀ other < warps, ticket ≤ c.word (run n) g other) fun n =>
        Rests g i stop (run n) ∧ (∀ other ∈ rest, ticket ≤ c.word (run n) g other) ∧
          Keeps ((run from').wave g i).regs ((run n).wave g i).regs [c.value, c.addr] [c.s] := by
  have rise : ∀ a b, origin ≤ a → a ≤ b → ∀ other < warps, c.word (run a) g other ≤ c.word (run b) g other := by
    intro a b after before other inside
    induction b, before using Nat.le_induction with
    | base => exact le_rfl
    | succ b later step => exact step.trans (rises b (after.trans later) other inside)
  intro rest
  induction rest with
  | nil =>
    rintro - from' pc stop - rfl rests - -
    exact .here ⟨rests, by simp, (Keeps.refl _).mono (by simp) (by simp)⟩
  | cons other rest ih =>
    intro small from' pc stop after placed rests acts mine
    obtain ⟨top, branch, offset, size, aim, turn, fetch, back, later⟩ := placed
    have inside := small other (by simp)
    have within : c.place other + 4 ≤ 2 ^ 32 := by unfold WarpRegs.place at *; omega
    obtain ⟨r', line, here, keeps⟩ := aimed ((run from').wave g i).regs within acts
    have last := waits_rise _ _ _ later
    have turn' := turn.rises
    refine ((Comes.line line steps aim rests rfl).goes aim).append (by omega) fun k₁ after₁ there => ?_
    obtain ⟨rests₁, regs₁⟩ := there
    rw [← regs₁] at here keeps
    have acts₁ := acts.keep keeps (by simp [apart.addr.symm]) (by simp)
    have mine₁ : (((run k₁).wave g i).regs.ssrc (.reg c.mine)).toNat = ticket :=
      (congrArg BitVec.toNat (keeps.2 _ (by simp))).trans mine
    have polled := poll_general (run := run) (from' := k₁) (done := fun n => ticket ≤ c.word (run n) g other) (space := .lds) (test := .ltU32)
      (edge := .reg c.mine) (limit := .lit 0) (stop := branch + size) (place := c.place other) (lane := lane)
      ⟨branch, offset, size, turn, fetch, back, rfl⟩ ⟨apart.value, apart.words, apart.high, apart.s, by simp⟩ (by simpa using apart.mineS)
      steps (fun n _ _ k _ _ => by
        change BitVec.ult (_ - 0#32) _ = true ↔ _
        rw [BitVec.sub_zero, ult_nat, mine₁, Nat.not_le]
        rfl) rests₁.pc rests₁.running rests₁.idle acts₁.one acts₁.blank here
    refine Goes.append (high := branch) (between := fun n => Rests g i (branch + size) (run n) ∧ ticket ≤ c.word (run n) g other ∧
      Keeps ((run k₁).wave g i).regs ((run n).wave g i).regs [c.value] [c.s]) ⟨fun n from_ => ?_, fun fair ends => ?_⟩ (by omega) fun k₂ after₂ there => ?_
    · rcases polled.1 n from_ with ⟨k, before, left⟩ | inside'
      · obtain ⟨later, pc', status, idle, keeps', seen, from_', before', over⟩ := left
        exact .inl ⟨k, later, before, ⟨status, pc', idle⟩, over.trans (rise seen k (by omega) before' other inside), keeps'⟩
      · exact .inr (inside_low turn inside')
    · obtain ⟨reached, ends⟩ := ends
      obtain ⟨k, later, pc', status, idle, keeps', seen, from_', before', over⟩ := polled.2 fair ⟨reached, fun n from_ => ends n from_ other inside⟩
      exact ⟨k, later, ⟨status, pc', idle⟩, over.trans (rise seen k (by omega) before' other inside), keeps'⟩
    · obtain ⟨rests₂, over, keeps₂⟩ := there
      have acts₂ := acts₁.keep keeps₂ (by simp [apart.value.symm]) (by simp [apart.s])
      have mine₂ : (((run k₂).wave g i).regs.sgpr c.mine).toNat = ticket :=
        (congrArg BitVec.toNat (keeps₂.2 _ (by simp [apart.mineS]))).trans mine₁
      refine (ih (fun found member => small found (by simp [member])) k₂ _ stop (by omega) later rests₂ acts₂ mine₂).weaken fun n from_ there => ?_
      obtain ⟨rests₃, words, keeps₃⟩ := there
      refine ⟨rests₃, fun found member => ?_, ((keeps.append keeps₂).append keeps₃).mono (by intro x; simp; tauto) (by intro x; simp)⟩
      rcases List.mem_cons.mp member with rfl | old
      · exact over.trans (rise k₂ n (by omega) from_ found inside)
      · exact words found old

theorem wait_code_expected : WaitCodeExpected Group waves := by
  intro program g i run c warps ticket from' pc stop lane apart bound placed steps rises rests acts mine
  have goes := (waits apart bound steps rises (List.range warps) (fun _ => List.mem_range.mp) from' pc stop le_rfl placed rests acts mine).weaken
    (goal' := Past c run g i warps ticket from' stop) fun n after there =>
      ⟨after, there.1, fun other inside => there.2.1 other (List.mem_range.mpr inside), there.2.2⟩
  refine ⟨fun n after => (goes.safe n after).imp (fun ⟨k, _, before, there⟩ => ⟨k, before, there⟩) And.left, fun fair ends => ?_⟩
  obtain ⟨k, -, there⟩ := goes.fair fair ends
  exact ⟨k, there⟩

theorem arrive_plain : ∀ instr ∈ c.arrive warps warp, instr.Plain := by
  intro instr member
  have cases_ : (∃ dst word, instr = .vop1 .mov dst (.scalar word)) ∨ (∃ dst data op, instr = .atomic op dst (.lds c.addr 0) data 0) ∨ instr = waitAll ∨
      (∃ dst src, instr = .readfirstlane dst src) ∨ (∃ dst a b op, instr = .sop2 op dst a b) ∨ (∃ op a b, instr = .scmp op a b) ∨
      (∃ dst a b, instr = .scselect32 dst a b) ∨ ∃ dst a, instr = .smov dst a := by
    simp only [WarpRegs.arrive, WarpRegs.look, WarpRegs.scan, WarpRegs.count, WarpRegs.aim, List.mem_append, List.mem_cons, List.mem_flatMap,
      List.not_mem_nil, or_false] at member
    aesop
  rcases cases_ with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | rfl | ⟨_, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;>
    intro r next <;> first | rfl | trivial

theorem numbered_barrier_expected : NumberedBarrierExpected Group waves := by
  intro program g i own run c warps warp from' pc top stop lane apart inside bound owns placed waits' steps same grows rests acts small behind
  have below : ∀ index ∈ [c.mine, c.low, c.s], index < execReg := by simp [apart.mine, apart.low, apart.s]
  have rises : ∀ k, from' ≤ k → ∀ other < warps, c.word (run k) g other ≤ c.word (run (k + 1)) g other := fun k after =>
    grows _ _ (run_reachable steps after) (steps k)
  have goes : Goes program g i run from' stop (∃ reached, ∀ n, reached ≤ n → ∀ other < warps, c.word (run n) g warp ≤ c.word (run n) g other) behind := by
    refine ((arrive_code_expected program g i own (run from') c warps warp lane apart inside bound owns acts grows small).goes arrive_plain steps same
      placed rests).append (waits_rise _ _ _ waits') fun k₁ after₁ there => ?_
    obtain ⟨rests₁, mid, from₁, to₁, wave, kept, before, after, takes, old, new, others, -, -, last, mine, keeps⟩ := there
    rw [← wave] at mine keeps
    have acts₁ := acts.keep keeps (by simp [apart.value.symm, apart.addr.symm]) below
    have word₁ : c.word (run k₁) g warp = c.word after g warp := (congrArg BitVec.toNat (same_read (space := .lds) kept owns)).trans last
    refine (waits apart bound steps rises (List.range warps) (fun _ => List.mem_range.mp) k₁ top stop after₁ waits' rests₁ acts₁ mine).weaken
      (fun n from_ there => ?_) fun ⟨reached, ends⟩ => ⟨max reached k₁, fun n from_ other small' => ?_⟩
    · exact ⟨by omega, there.1, (keeps.append there.2.2).mono (by intro x; simp; tauto) (by intro x; simp), before, after,
        takes.widen .start (to₁.trans (run_reachable steps from_)), old, new, others, fun other small' => there.2.1 other (List.mem_range.mpr small')⟩
    · rw [← word₁]
      refine le_trans ?_ (ends n (by omega) other small')
      exact (grows.reach (run_reachable steps after₁) (run_reachable steps (by omega)) inside)
  refine ⟨fun n after => (goes.safe n after).imp (fun ⟨k, _, before, there⟩ => ⟨k, before, there⟩) And.left, fun fair ends => ?_⟩
  obtain ⟨k, -, there⟩ := goes.fair fair ends
  exact ⟨k, there⟩

end AMDGPU.Lowering.Rows
