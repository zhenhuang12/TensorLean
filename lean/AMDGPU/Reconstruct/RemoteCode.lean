import AMDGPU.Lowering.Instr.Phase
import AMDGPU.Reconstruct.WordCode

/-! Proofs for the copy between two workgroups and for a request for a cluster. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {live : Nat → Prop} {own : Space → Nat → Prop} {run : Nat → Machine Group waves} {lane : Fin 64} {ends : Prop}

open WordRegs

namespace RemoteRegs

variable {c : RemoteRegs} {p : RemotePlaces}

/-- The arrival at step `t`. Until then the bytes of `own` stay. -/
theorem arrives {bar expected pc stop k : Nat} (apart : c.Apart) (fits : bar < 2 ^ 32) (placed : PlacedAt program pc (c.arrive bar) stop)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live own g i run k) (rests : Rests g i pc (run k))
    (ready : c.toWordRegs.Ready ((run k).wave g i).regs lane) (limit : LaneIs ((run k).wave g i).regs c.limit lane (phaseLimit expected)) :
    Course program g i run k stop (fun m => Stay live (Except' own .lds bar) g run k m) ends fun m => Rests g i stop (run m) ∧
      Stay live (Except' own .lds bar) g run k m ∧ Keeps ((run k).wave g i).regs ((run m).wave g i).regs [c.addr, c.addr + 1] [] ∧
      ∃ t, k < t ∧ t < m ∧ Stay live own g run k t ∧ ArrivesAt g bar expected (run t) (run (t + 1)) := by
  have away := apart.kept c.limit (by simp)
  have all : ∀ {word : Word} m t, Stay live own g run k t → WordStep g .lds bar word (run t) (run (t + 1)) → Stay live own g run (t + 1) m →
      Stay live (Except' own .lds bar) g run k m := fun {_} m t first step last =>
    ((first.fewer fun _ _ inside => inside.1).next fun _ => WordStep.except step).trans (last.fewer fun _ _ inside => inside.1)
  refine (WordRegs.acts (space := .lds) (op := .inc) (dst := none) (data := c.limit) apart.words fits placed steps alone rests ready limit
    (by simp at away ⊢; tauto) (by decide) nofun).weaken (fun m _ there => ?_) fun m _ there => there.elim (fun kept => kept.fewer fun _ _ inside => inside.1)
      fun ⟨t, done⟩ => all m t done.2.2.1 done.2.2.2.2 done.2.2.2.1
  obtain ⟨rests', keeps, t, ⟨from_, before, first, last, step⟩, -⟩ := there
  refine ⟨rests', all m t first step last, keeps.mono (by simp) (by simp), t, from_, before, first, fun phase valid tx same old => ?_, step.place.2, step.groups, step.other .global (by decide)⟩
  have word := (phase_word_expected phase valid tx).2.2.2.2.2.1 _ old
  rw [same] at word
  exact (congrArg BitVec.toNat step.place.1).trans word

/-- From step `s` on the buffer has the source, and `sent` has the next number. -/
structure Filled (p : RemotePlaces) (run : Nat → Machine Group waves) (total : Nat → Nat) (source : Nat → Word) (round k m s : Nat) : Prop where
  order : k < s ∧ s < m
  before : ∀ j, k ≤ j → j ≤ s → total j = round
  after : ∀ j, s < j → j ≤ m → ∀ w < p.words, (run j).global.read (p.buffer + 4 * w) = source w
  next : total (s + 1) = round + 1

theorem sends {pc stop k round : Nat} {total : Nat → Nat} (apart : c.Apart) (legal : Legal p) (placed : PlacedAt program pc (c.send p) stop)
    (steps : ∀ k, (run k).Step program (run (k + 1)))
    (alone : Alone live (fun space byte => Words .lds p.src p.words space byte ∨ Words .global p.buffer p.words space byte ∨
      WordAt .global p.sent space byte) g i run k)
    (rests : Rests g i pc (run k)) (ready : c.Ready ((run k).wave g i).regs lane) (totals : Totals run p.sent total) (sent : total k = round)
    (buffer : ∀ w < p.words, Clean run 0 .global (p.buffer + 4 * w)) :
    let source (w : Nat) : Word := ((run k).lds g).read (p.src + 4 * w)
    Course program g i run k stop (fun m => Lives live k m → total m = round ∨ ∃ s, Filled p run total source round k m s) ends fun m =>
      Rests g i stop (run m) ∧ (Lives live k m → ∃ s, Filled p run total source round k m s) := by
  intro source
  obtain ⟨middle, copy, signal⟩ := placed.split
  have low := signal.rises
  have legal := legal
  have room := legal.sent
  have inSent : ∀ x < 4, Outside (fun space byte => Words .lds p.src p.words space byte ∨ Words .global p.buffer p.words space byte ∨
      WordAt .global p.sent space byte) .global p.buffer p.words .global (p.sent + x) := fun x less =>
    ⟨.inr (.inr ⟨rfl, by omega, by omega⟩), fun inside => by have := inside.2.1; have := inside.2.2; have := legal.apart; omega⟩
  have still : ∀ m, Stay live (Outside (fun space byte => Words .lds p.src p.words space byte ∨ Words .global p.buffer p.words space byte ∨
      WordAt .global p.sent space byte) .global p.buffer p.words) g run k m → Lives live k m → ∀ j, k ≤ j → j ≤ m → total j = round :=
    fun m stay lives j after before => (totals.still after fun q low high => congrArg BitVec.toNat
      (stay.read (space := .global) inSent low (high.trans before) (lives.part le_rfl (high.trans before)))).trans sent
  have fits : ∀ w < p.words, Fits .lds (p.src + 4 * w) := fun w few => by
    change p.src + 4 * w < 2 ^ 32
    have := legal.src
    omega
  have fits' : ∀ w < p.words, Fits .global (p.buffer + 4 * w) := fun w few => by
    change p.buffer + 4 * w < 2 ^ 64
    have := legal.buffer
    omega
  have copied := WordRegs.copies (ends := ends) (from' := (.lds, p.src)) (to' := (.global, p.buffer)) (source := source) (known := True) apart.words fits fits'
    steps alone rests ready.words (fun w few x less => .inr (.inl ⟨rfl, by omega, by omega⟩))
    (fun w few => ⟨nofun, (buffer w few).later (Nat.zero_le _)⟩)
    (fun _ j after stay lives w few => stay.read (space := .lds) (place := p.src + 4 * w)
      (fun x less => ⟨.inl ⟨rfl, by omega, by omega⟩, fun never => by cases never.1⟩) after le_rfl lives) p.words le_rfl middle copy
  refine Course.append (copied.weaken (fun _ _ there => there) fun m after stay lives => .inl (still m stay lives m after le_rfl))
    low fun k₁ after₁ there => ?_
  obtain ⟨rests₁, keeps₁, kept₁, done₁⟩ := there
  have ready₁ := ready.words.keep apart.words keeps₁ (List.Subset.refl _) (by simp)
  have away := apart.kept c.one (by simp)
  have one : LaneIs ((run k₁).wave g i).regs c.one lane 1 := LaneIs.keep ready.one keeps₁ (by simpa [WordRegs.vector] using away)
  have filled : ∀ m s, k₁ < s ∧ s < m ∧ Stay live (fun space byte => Words .lds p.src p.words space byte ∨ Words .global p.buffer p.words space byte ∨
      WordAt .global p.sent space byte) g run k₁ s ∧ Stay live (fun space byte => Words .lds p.src p.words space byte ∨
      Words .global p.buffer p.words space byte ∨ WordAt .global p.sent space byte) g run (s + 1) m ∧
      WordStep g .global p.sent (AtomicOp.add.eval (((run s).memory g .global).read p.sent) 1 0)
        (run s) (run (s + 1)) → Lives live k m → Filled p run total source round k m s := by
    rintro m s ⟨from_, before, first, last, step⟩ lives
    have before' := still s (kept₁.trans (first.fewer fun _ _ inside => inside.1)) (lives.part le_rfl (by omega))
    have inBuffer : ∀ w < p.words, Owns (fun space byte => Words .lds p.src p.words space byte ∨ Words .global p.buffer p.words space byte ∨
      WordAt .global p.sent space byte) .global (p.buffer + 4 * w) := fun w small x less => .inr (.inl ⟨rfl, by omega, by omega⟩)
    refine ⟨⟨by omega, before⟩, before', fun j after upto w small => ?_, ?_⟩
    · have a := done₁ trivial (lives.part le_rfl (by omega)) w small
      have b := first.read (inBuffer w small) first.le le_rfl (lives.part after₁ (by omega))
      have c' : ((run (s + 1)).memory g .global).read (p.buffer + 4 * w) = ((run s).memory g .global).read (p.buffer + 4 * w) :=
        same_read (own := Words .global p.buffer p.words) (step.same fun byte inside => by
          have := inside.2.1
          have := inside.2.2
          have := legal.apart
          omega) fun x less => ⟨rfl, by omega, by omega⟩
      exact (last.read (inBuffer w small) after upto (lives.part (by omega) upto)).trans (c'.trans (b.trans a))
    · have new : counter (run (s + 1)) p.sent = (counter (run s) p.sent + 1) % 2 ^ 32 :=
        (congrArg BitVec.toNat step.place.1).trans (BitVec.toNat_add ..)
      have old := before' s (by omega) le_rfl
      have := totals.rises s
      have := totals.slow s
      rw [totals.word, totals.word] at new
      omega
  refine (WordRegs.acts (space := .global) (op := .add) (dst := none) (data := c.one) apart.words (show p.sent < 2 ^ 64 by omega) signal steps
    (alone.later after₁) rests₁ ready₁ one (by simp at away ⊢; tauto) (by decide) fun _ n _ b small => totals.settled n b small).weaken (fun m after₂ there => ?_) fun m after₂ there lives => ?_
  · obtain ⟨rests₂, -, s, done, -⟩ := there
    exact ⟨rests₂, fun lives => ⟨s, filled m s done lives⟩⟩
  · rcases there with kept | ⟨s, done⟩
    · exact .inl (still m (kept₁.trans (kept.fewer fun _ _ inside => inside.1)) lives m (by omega) le_rfl)
    · exact .inr ⟨s, filled m s done lives⟩

/-- The receiver. `source` is what the buffer has once `sent` has the next number. -/
theorem receives {pc stop k round expected : Nat} {total : Nat → Nat} {source : Nat → Word} (apart : c.Apart) (legal : Legal p) (placed : c.Receives p program pc stop)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live (Words .lds p.dst p.words) g i run k) (rests : Rests g i pc (run k))
    (ready : c.Ready ((run k).wave g i).regs lane) (limit : LaneIs ((run k).wave g i).regs c.limit lane (phaseLimit expected))
    (want : (((run k).wave g i).regs.sgpr c.want).toNat = (round + 1) % 2 ^ 32) (totals : Totals run p.sent total)
    (near : ∀ j, k ≤ j → live j → NearCount (total j) (round + 1))
    (reads : ∀ j, k ≤ j → round + 1 ≤ total j → Lives live k j → ∀ w < p.words, (run j).global.read (p.buffer + 4 * w) = source w)
    (buffer : ∀ w < p.words, Clean run 0 .global (p.buffer + 4 * w)) :
    Course program g i run k stop (fun _ => True) (∃ reached, ∀ j, reached ≤ j → round + 1 ≤ total j ∧ NearCount (total j) (round + 1)) fun m => Rests g i stop (run m) ∧
      (Lives live k m → ∃ t, k ≤ t ∧ t < m ∧ round + 1 ≤ total t ∧ ArrivesAt g p.bar expected (run t) (run (t + 1)) ∧
        ∀ w < p.words, ((run t).lds g).read (p.dst + 4 * w) = source w) := by
  obtain ⟨middle, wait, placed⟩ := placed
  obtain ⟨middle', copy, arrive⟩ := placed.split
  have low := copy.rises
  have low' := arrive.rises
  have away := apart.kept c.limit (by simp)
  refine Course.append ((WordRegs.waits apart.words (show p.sent < 2 ^ 64 by have := legal.sent; omega) wait steps alone rests ready.words want totals near).weaken
    (fun _ _ there => there) fun _ _ _ => trivial) (by omega) fun k₁ after₁ there => ?_
  obtain ⟨rests₁, -, keeps₁, seen, from_, before, came, -⟩ := there
  have ready₁ := ready.words.keep apart.words keeps₁ (List.Subset.refl _) (by simpa using apart.words.below)
  have fits : ∀ w < p.words, Fits .global (p.buffer + 4 * w) := fun w few => by
    change p.buffer + 4 * w < 2 ^ 64
    have := legal.buffer
    omega
  have fits' : ∀ w < p.words, Fits .lds (p.dst + 4 * w) := fun w few => by
    change p.dst + 4 * w < 2 ^ 32
    have := legal.dst
    omega
  have copied := WordRegs.copies (ends := ∃ reached, ∀ j, reached ≤ j → round + 1 ≤ total j ∧ NearCount (total j) (round + 1)) (from' := (.global, p.buffer)) (to' := (.lds, p.dst)) (source := source) (known := Lives live k k₁) apart.words
    fits fits' steps (alone.later after₁) rests₁ ready₁ (fun w few x less => ⟨rfl, by omega, by omega⟩)
    (fun w few => ⟨(buffer w few).later (Nat.zero_le _), nofun⟩)
    (fun known j after _ lives w few => reads j (by omega) ((came known).trans (totals.up (by omega))) (fun q low high =>
      (Nat.lt_or_ge q k₁).elim (known q low) fun late => lives q late high) w few) p.words le_rfl middle' copy
  refine Course.append (copied.weaken (fun _ _ there => there) fun _ _ _ => trivial) (by omega) fun k₂ after₂ there => ?_
  obtain ⟨rests₂, keeps₂, -, done⟩ := there
  have ready₂ := ready₁.keep apart.words keeps₂ (List.Subset.refl _) (by simp)
  have limit₂ := limit.keep (keeps₁.append keeps₂) (by simp at away; simp [WordRegs.vector, away])
  refine (arrives apart (show p.bar < 2 ^ 32 by have := legal.bar; omega) arrive steps (alone.later (by omega)) rests₂ ready₂ limit₂).weaken
    (fun m after₃ there => ?_) fun _ _ _ => trivial
  obtain ⟨rests₃, -, -, t, from', before', kept, step⟩ := there
  refine ⟨rests₃, fun lives => ⟨t, by omega, before', (came (lives.part le_rfl (by omega))).trans (totals.up (by omega)), step, fun w small => ?_⟩⟩
  have here := done (lives.part le_rfl (by omega)) (lives.part after₁ (by omega)) w small
  exact (kept.read (space := .lds) (fun x less => ⟨rfl, by omega, by omega⟩) kept.le le_rfl (lives.part (by omega) (by omega))).trans here

/-- The code of a request. `own` has the words of the answer and bytes of global memory apart from the counter, which stay. -/
theorem requests {place clusters dst bar expected pc stop k : Nat} (apart : c.Apart) (wantBelow : c.want < execReg) (placeFits : place + 4 ≤ 2 ^ 64)
    (dstFits : dst + 16 ≤ 2 ^ 32) (barFits : bar + 4 ≤ 2 ^ 32) (away : bar + 4 ≤ dst ∨ dst + 16 ≤ bar) (clustersFit : clusters < 2 ^ 32)
    (placed : PlacedAt program pc (c.request place clusters dst bar) stop) (steps : ∀ k, (run k).Step program (run (k + 1)))
    (alone : Alone live own g i run k) (has : ∀ byte, Words .lds dst 4 .lds byte → own .lds byte)
    (clear' : ∀ byte, own .global byte → byte < place ∨ place + 4 ≤ byte) (rests : Rests g i pc (run k))
    (ready : c.Ready ((run k).wave g i).regs lane) (limit : LaneIs ((run k).wave g i).regs c.limit lane (phaseLimit expected))
    (clean : Clean run k .global place) :
    Course program g i run k stop (fun m => Stay live (fun space byte => space = .global ∧ own space byte) g run k m) ends fun m => Rests g i stop (run m) ∧
      c.Ready ((run m).wave g i).regs lane ∧ Stay live (fun space byte => space = .global ∧ own space byte) g run k m ∧
      (Lives live k m → ∃ claim t, k ≤ claim ∧ claim < t ∧ t < m ∧ (run (claim + 1)).lds = (run claim).lds ∧
        counter (run (claim + 1)) place = (counter (run claim) place + 1) % 2 ^ 32 ∧
        (∀ byte, byte < place ∨ place + 4 ≤ byte → (run (claim + 1)).global byte = (run claim).global byte) ∧ ArrivesAt g bar expected (run t) (run (t + 1)) ∧
        ∀ word < 4, ((run t).lds g).read (dst + 4 * word) = answerWord clusters (counter (run claim) place) word ∧
          ((run m).lds g).read (dst + 4 * word) = answerWord clusters (counter (run claim) place) word) := by
  have value := apart.words.value
  have blank := apart.words.blank
  have keptOne := apart.kept c.one (by simp)
  have keptLimit := apart.kept c.limit (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at value blank keptOne keptLimit
  have global_part : ∀ place' space byte, space = .global ∧ own space byte → Except' own .lds place' space byte := fun place' space byte inside =>
    ⟨inside.2, fun word => absurd (word.1.symm.trans inside.1) (by decide)⟩
  have all₁ : ∀ m t, k < t ∧ t < m ∧ Stay live own g run k t ∧ Stay live own g run (t + 1) m ∧
      WordStep g .global place (AtomicOp.add.eval (((run t).memory g .global).read place) 1 0) (run t) (run (t + 1)) →
      Stay live (fun space byte => space = .global ∧ own space byte) g run k m := fun m t ⟨_, _, first, last, step⟩ =>
    ((first.fewer fun _ _ inside => inside.2).next fun _ => step.same fun byte inside => clear' byte inside.2).trans (last.fewer fun _ _ inside => inside.2)
  obtain ⟨pc₁, placed₁, placed⟩ := placed.split
  obtain ⟨pc₂, placed₂, placed⟩ := placed.split
  obtain ⟨pc₃, placed₃, placed⟩ := placed.split
  obtain ⟨pc₄, placed₄, placed⟩ := placed.split
  obtain ⟨pc₅, placed₅, placed₆⟩ := placed.split
  obtain ⟨pc₂', line₂, store₂⟩ := placed₂.split
  obtain ⟨pc₃', line₃, store₃⟩ := placed₃.split
  have low₁ := line₂.rises
  have low₂ := store₂.rises
  have low₃ := line₃.rises
  have low₄ := store₃.rises
  have low₅ := placed₄.rises
  have low₆ := placed₅.rises
  have low₇ := placed₆.rises
  have owns : ∀ word < 4, Owns own .lds (dst + 4 * word) := fun word small x less => has _ ⟨rfl, by omega, by omega⟩
  have others : ∀ place', ∀ word < 4, (dst + 4 * word + 4 ≤ place' ∨ place' + 4 ≤ dst + 4 * word) →
      Owns (Except' own .lds place') .lds (dst + 4 * word) := fun place' word small apart' x less =>
    ⟨owns word small x less, fun inside => by have := inside.2.1; have := inside.2.2; omega⟩
  refine Course.append ((WordRegs.acts (space := .global) (op := .add) (dst := some c.value) (data := c.one) apart.words (show place < 2 ^ 64 by omega) placed₁ steps
    alone rests ready.words ready.one (by simpa using ⟨keptOne.1, keptOne.2.1⟩) (by decide) clean).weaken (fun _ _ there => there) fun m _ there => there.elim (fun kept => kept.fewer fun _ _ inside => inside.2) fun ⟨t, done⟩ => all₁ m t done) (by omega)
    fun k₁ after₁ there => ?_
  obtain ⟨rests₁, keeps₁, claim, done₁, got⟩ := there
  have stay₁ := all₁ k₁ claim done₁
  obtain ⟨from₁, before₁, -, -, step⟩ := done₁
  have got := got _ rfl
  have ready₁ := ready.words.keep apart.words keeps₁ (by clear * -; intro x; simp [WordRegs.vector]) (by simp)
  obtain ⟨r₁, run₁, number, keepsA⟩ := lane_step c.t c.value ((run k₁).wave g i).regs lane ready₁.one
  obtain ⟨r₂, run₂, flag, keepsB⟩ := scalar_compare .ltU32 (.reg c.t) (.lit (BitVec.ofNat 32 clusters)) r₁
  obtain ⟨r₃, run₃, want, keepsC⟩ := scalar_select c.want (.lit 1) (.lit 0) r₂
  have want : r₃.sgpr c.want = answerWord clusters (counter (run claim) place) 1 := by
    rw [want, flag]
    change (if BitVec.ult (r₁.sgpr c.t) (BitVec.ofNat 32 clusters) = true then (1 : Word) else 0) = if counter (run claim) place < clusters then 1 else 0
    have same : BitVec.ult (r₁.sgpr c.t) (BitVec.ofNat 32 clusters) = true ↔ counter (run claim) place < clusters := by
      rw [ult_nat, number, show (((run k₁).wave g i).regs.vgpr c.value)[lane] = _ from got, BitVec.toNat_ofNat, Nat.mod_eq_of_lt clustersFit]
      rfl
    simp only [same]
  have belowT : ∀ index ∈ ([c.t] ++ []) ++ [c.want], index < execReg := by
    have := apart.words.below
    simp [wantBelow, this]
  refine Course.append ((Course.line ((run₁.append run₂).append run₃) steps (alone.later after₁) line₂ rests₁ rfl).weaken (fun _ _ there => there)
    fun _ _ kept => stay₁.trans (kept.fewer fun _ _ inside => inside.2)) (by omega) fun k₂ after₂ there => ?_
  obtain ⟨rests₂, regs₂, kept₂⟩ := there
  have stay₂ := stay₁.trans (kept₂.fewer fun _ _ inside => inside.2)
  have keeps₂ := (keepsA.append keepsB).append keepsC
  rw [← regs₂] at keeps₂ want
  have ready₂ := ready₁.keep apart.words keeps₂ (by simp) belowT
  have first : LaneIs ((run k₂).wave g i).regs c.value lane (answerWord clusters (counter (run claim) place) 0) := by
    refine (got.keep keeps₂ (by simp)).trans (BitVec.eq_of_toNat_eq ?_)
    change _ = (BitVec.ofNat 32 (counter (run claim) place)).toNat
    rw [BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (BitVec.isLt _)).symm
  refine Course.append ((WordRegs.stores (space := .lds) (register := c.value) (place := dst) apart.words (show dst < 2 ^ 32 by omega) store₂ steps
    (alone.later (by omega)) rests₂ ready₂ first (by simpa using ⟨value.2.1, value.2.2⟩) (owns 0 (by omega)) nofun).weaken (fun _ _ there => there) fun _ _ kept => stay₂.trans (kept.fewer (global_part _)))
    (by omega) fun k₃ after₃ there => ?_
  obtain ⟨rests₃, keeps₃, kept₃, word₀⟩ := there
  have stay₃ := stay₂.trans (kept₃.fewer (global_part _))
  have ready₃ := ready₂.keep apart.words keeps₃ (by simp [WordRegs.vector]) (by simp)
  obtain ⟨r₄, run₄, moved, keepsD⟩ := mov_scalar c.value c.want ((run k₃).wave g i).regs
  have moved : LaneIs r₄ c.value lane (answerWord clusters (counter (run claim) place) 1) :=
    ((Single.mk ready₃.one).writes moved).trans ((keeps₃.2 _ (by simp)).trans want)
  refine Course.append ((Course.line run₄ steps (alone.later (by omega)) line₃ rests₃ rfl).weaken (fun _ _ there => there)
    fun _ _ kept => stay₃.trans (kept.fewer fun _ _ inside => inside.2)) (by omega) fun k₄ after₄ there => ?_
  obtain ⟨rests₄, regs₄, kept₄⟩ := there
  have stay₄ := stay₃.trans (kept₄.fewer fun _ _ inside => inside.2)
  rw [← regs₄] at keepsD moved
  have ready₄ := ready₃.keep apart.words keepsD (by simp [WordRegs.vector]) (by simp)
  refine Course.append ((WordRegs.stores (space := .lds) (register := c.value) (place := dst + 4) apart.words (show dst + 4 < 2 ^ 32 by omega) store₃ steps
    (alone.later (by omega)) rests₄ ready₄ moved (by simpa using ⟨value.2.1, value.2.2⟩) (owns 1 (by omega)) nofun).weaken (fun _ _ there => there) fun _ _ kept => stay₄.trans (kept.fewer (global_part _)))
    (by omega) fun k₅ after₅ there => ?_
  obtain ⟨rests₅, keeps₅, kept₅, word₁⟩ := there
  have stay₅ := stay₄.trans (kept₅.fewer (global_part _))
  have ready₅ := ready₄.keep apart.words keeps₅ (by simp [WordRegs.vector]) (by simp)
  refine Course.append ((WordRegs.stores (space := .lds) (register := c.blank) (place := dst + 8) apart.words (show dst + 8 < 2 ^ 32 by omega) placed₄ steps
    (alone.later (by omega)) rests₅ ready₅ ready₅.blank (by simpa using blank) (owns 2 (by omega)) nofun).weaken (fun _ _ there => there) fun _ _ kept => stay₅.trans (kept.fewer (global_part _)))
    (by omega) fun k₆ after₆ there => ?_
  obtain ⟨rests₆, keeps₆, kept₆, word₂⟩ := there
  have stay₆ := stay₅.trans (kept₆.fewer (global_part _))
  have ready₆ := ready₅.keep apart.words keeps₆ (by simp [WordRegs.vector]) (by simp)
  refine Course.append ((WordRegs.stores (space := .lds) (register := c.blank) (place := dst + 12) apart.words (show dst + 12 < 2 ^ 32 by omega) placed₅ steps
    (alone.later (by omega)) rests₆ ready₆ ready₆.blank (by simpa using blank) (owns 3 (by omega)) nofun).weaken (fun _ _ there => there) fun _ _ kept => stay₆.trans (kept.fewer (global_part _)))
    (by omega) fun k₇ after₇ there => ?_
  obtain ⟨rests₇, keeps₇, kept₇, word₃⟩ := there
  have stay₇ := stay₆.trans (kept₇.fewer (global_part _))
  have ready₇ := ready₆.keep apart.words keeps₇ (by simp [WordRegs.vector]) (by simp)
  have limit₇ : LaneIs ((run k₇).wave g i).regs c.limit lane (phaseLimit expected) := by
    have all := (((((keeps₁.append keeps₂).append keeps₃).append keepsD).append keeps₅).append keeps₆).append keeps₇
    exact LaneIs.keep limit all (by simp [keptLimit])
  refine (arrives apart (show bar < 2 ^ 32 by omega) placed₆ steps (alone.later (by omega)) rests₇ ready₇ limit₇).weaken (fun m after₈ there => ?_)
    fun _ _ kept => stay₇.trans (kept.fewer (global_part _))
  obtain ⟨rests₈, still₈, keeps₈, t, from₈, before₈, kept₈, arrival⟩ := there
  have ready₈ := ready₇.keep apart.words keeps₈ (by simp [WordRegs.vector]) (by simp)
  have one₈ : LaneIs ((run m).wave g i).regs c.one lane 1 := by
    have all := ((((((keeps₁.append keeps₂).append keeps₃).append keepsD).append keeps₅).append keeps₆).append keeps₇).append keeps₈
    exact LaneIs.keep ready.one all (by simp [keptOne])
  refine ⟨rests₈, ⟨ready₈, one₈⟩, stay₇.trans (still₈.fewer (global_part _)), fun lives => ⟨claim, t, by omega, by omega, before₈, ?_, ?_, step.place.2, arrival, ?_⟩⟩
  · funext h
    by_cases same : h = g
    · rw [same]
      exact step.other .lds (by decide)
    · exact step.groups h same
  · exact (congrArg BitVec.toNat step.place.1).trans (BitVec.toNat_add _ _)
  · intro word small
    have part : ∀ a b, k ≤ a → b ≤ m → Lives live a b := fun a b low high => lives.part low high
    have early : ((run k₇).lds g).read (dst + 4 * word) = answerWord clusters (counter (run claim) place) word := by
      match word, small with
      | 0, _ =>
        have a := kept₄.read (owns 0 (by omega)) kept₄.le le_rfl (part _ _ (by omega) (by omega))
        have b := kept₅.read (others (dst + 4) 0 (by omega) (by omega)) kept₅.le le_rfl (part _ _ (by omega) (by omega))
        have c' := kept₆.read (others (dst + 8) 0 (by omega) (by omega)) kept₆.le le_rfl (part _ _ (by omega) (by omega))
        have d := kept₇.read (others (dst + 12) 0 (by omega) (by omega)) kept₇.le le_rfl (part _ _ (by omega) (by omega))
        exact d.trans (c'.trans (b.trans (a.trans (word₀ (part _ _ (by omega) (by omega))))))
      | 1, _ =>
        have c' := kept₆.read (others (dst + 8) 1 (by omega) (by omega)) kept₆.le le_rfl (part _ _ (by omega) (by omega))
        have d := kept₇.read (others (dst + 12) 1 (by omega) (by omega)) kept₇.le le_rfl (part _ _ (by omega) (by omega))
        exact d.trans (c'.trans (word₁ (part _ _ (by omega) (by omega))))
      | 2, _ =>
        have d := kept₇.read (others (dst + 12) 2 (by omega) (by omega)) kept₇.le le_rfl (part _ _ (by omega) (by omega))
        exact d.trans (word₂ (part _ _ (by omega) (by omega)))
      | 3, _ => exact word₃ (part _ _ (by omega) (by omega))
    have apart' : dst + 4 * word + 4 ≤ bar ∨ bar + 4 ≤ dst + 4 * word := by omega
    exact ⟨(kept₈.read (owns word small) kept₈.le le_rfl (part _ _ (by omega) (by omega))).trans early,
      (still₈.read (others bar word small apart') still₈.le le_rfl (part _ _ (by omega) le_rfl)).trans early⟩

end RemoteRegs

open RemoteRegs in
theorem remote_copy_expected : RemoteCopyExpected Group waves := by
  intro program run c c' p total sender receiver round expected goSend goTake pcSend pcTake stopSend stopTake laneSend laneTake apart apart' legal positive
    sending receiving steps restsSend readySend restsTake readyTake limit want rules taken
  have send := fun ends => Course.strip (ends := ends) positive (sends apart legal sending steps rules.sends restsSend readySend rules.totals rules.sent rules.buffer)
  have late : ∀ j, round + 1 ≤ total j → goSend < j := fun j some_ => by
    by_contra early
    have := rules.totals.up (a := j) (b := goSend) (by omega)
    have := rules.sent
    omega
  have reads : ∀ j, goTake ≤ j → round + 1 ≤ total j → Lives (NotYet receiver.1 receiver.2 run goTake stopTake) goTake j →
      ∀ w < p.words, (run j).global.read (p.buffer + 4 * w) = ((run goSend).lds sender.1).read (p.src + 4 * w) := fun j _ some_ lives w small' => by
    have after := late j some_
    rcases (send True).safe j (Nat.le_of_lt after) with ⟨b, -, before, rests, s, filled⟩ | ⟨-, early | ⟨s, filled⟩⟩
    · have here := filled.after b filled.order.2 le_rfl w small'
      have past : goSend < b := filled.order.1.trans filled.order.2
      have all : ∀ q, b ≤ q → q ≤ j → (run q).global.read (p.buffer + 4 * w) = (run b).global.read (p.buffer + 4 * w) := fun q from_ => by
        induction q, from_ using Nat.le_induction with
        | base => exact fun _ => rfl
        | succ q from_ step =>
          intro upto
          refine (rules.held q b past from_ rests (fun b' low high => ?_) w small').trans (step (by omega))
          exact lives q (by omega) (by omega) b' low high
      exact (all j before le_rfl).trans here
    · omega
    · exact filled.after j filled.order.2 le_rfl w small'
  have take := Course.strip (during := fun _ => True) (ends := ∃ reached, ∀ j, reached ≤ j → round + 1 ≤ total j) positive
    ((receives apart' legal receiving steps rules.takes restsTake readyTake limit want rules.totals rules.near reads rules.buffer).weaken (fun _ _ there => there)
      (fun _ _ _ _ => trivial) fun ⟨never, reached, all⟩ => ⟨max reached goTake, fun j after => ⟨all j (by omega), rules.near j (by omega) (never j (by omega))⟩⟩)
  have done : ∀ b, (Rests receiver.1 receiver.2 stopTake (run b) ∧ ∃ t, goTake ≤ t ∧ t < b ∧ round + 1 ≤ total t ∧
      ArrivesAt receiver.1 p.bar expected (run t) (run (t + 1)) ∧
      ∀ w < p.words, ((run t).lds receiver.1).read (p.dst + 4 * w) = ((run goSend).lds sender.1).read (p.src + 4 * w)) → taken b :=
    fun b ⟨rests, t, from_, before, some_, step, data⟩ => ⟨rests, t, late t some_, from_, before, step, data⟩
  refine ⟨fun k after => ((send True).safe k after).imp (fun ⟨b, low, before, there⟩ => ⟨b, low, before, there.1⟩) fun inside => inside.1.1,
    fun k after => (take.safe k after).imp (fun ⟨b, _, before, there⟩ => ⟨b, before, done b there⟩) fun inside => inside.1.1, fun fair => ?_⟩
  obtain ⟨b, low, rests, s, filled⟩ := (send True).fair fair trivial
  obtain ⟨b', -, there⟩ := take.fair fair ⟨s + 1, fun j after => filled.next.ge.trans (rules.totals.up after)⟩
  exact ⟨⟨b, low, rests⟩, b', done b' there⟩

theorem mapa_expected : MapaExpected := by
  intro a rank
  refine ⟨by omega, by omega, fun a' rank' => ?_⟩
  omega

theorem answer_expected : AnswerExpected := by
  intro clusters number small
  by_cases some_ : number < clusters <;> simp [decodeAnswer, answerWord, some_, Nat.mod_eq_of_lt (show number < 4294967296 from small)]

open RemoteRegs in
theorem try_cancel_expected : TryCancelExpected Group waves := by
  intro program g i run c place clusters dst bar expected from' pc stop lane apart wantBelow positive placeFits dstFits barFits away clustersFit placed steps rests
    ready limit clean alone answered
  have course := Course.strip (during := fun _ => True) (ends := True) (goal := answered) positive ((requests (own := Words .lds dst 4) apart wantBelow placeFits dstFits barFits away
    clustersFit placed steps alone (fun _ inside => inside) (fun _ inside => absurd inside.1 (by decide)) rests ready limit clean).weaken (fun m _ there =>
      ⟨there.1, fun lives => let ⟨claim, t, a, b, c', d, e, f, h, words⟩ := there.2.2.2 lives
        ⟨there.1, claim, t, a, b, c', d, e, f, h, fun word small => (words word small).1⟩⟩) (fun _ _ _ _ => trivial) fun _ => trivial)
  refine ⟨fun k after => (course.safe k after).imp (fun ⟨b, _, before, there⟩ => ⟨b, before, there.2⟩) fun inside => inside.1.1, fun fair => ?_⟩
  obtain ⟨b, -, there⟩ := course.fair fair trivial
  exact ⟨b, there.2⟩

end AMDGPU.Lowering.Rows
