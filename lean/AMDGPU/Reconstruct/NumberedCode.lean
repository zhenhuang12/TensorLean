import AMDGPU.Reconstruct.NumberedCodeSpec
import AMDGPU.Reconstruct.WordCode

/-! Proofs for the code of a barrier without a thread count. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {live : Nat → Prop} {own : Space → Nat → Prop} {run : Nat → Machine Group waves} {lane : Fin 64} {ends known : Prop} {c : WarpRegs}
  {over : Nat → Nat → Prop} {level : Nat → Nat → Nat} {warps warp mine : Nat}

/-! ### Numbers of rounds -/

theorem levels_settled {round : WarpRound} {over : Nat → Prop} {level : Nat → Nat}
    (live : ∀ warp < warps, warp ∉ round.ended → ¬over warp ∧ level warp = if warp ∈ round.arrived then round.number + 1 else round.number)
    (ended : ∀ warp < warps, warp ∈ round.ended → over warp) : LevelsStand warps (WarpRound.settle warps round) over level := by
  unfold WarpRound.settle
  split_ifs with done
  · refine ⟨fun warp small alive => ⟨(live warp small alive).1, ?_⟩, ended, fun again => again.1 rfl⟩
    rw [(live warp small alive).2, ite_eq_left ((done.2 warp small).resolve_left alive), ite_eq_right List.not_mem_nil]
  · exact ⟨live, ended, done⟩

theorem barrier_levels_expected : BarrierLevelsExpected := by
  intro warps some_
  refine ⟨⟨fun _ _ _ => ⟨id, rfl⟩, fun _ _ member => absurd member List.not_mem_nil, fun done => done.1 rfl⟩, ?_⟩
  intro round over level stands warp small alive
  have least : ∀ other < warps, over other ∨ round.number ≤ level other := fun other inside => by
    by_cases gone : other ∈ round.ended
    · exact .inl (stands.ended other inside gone)
    · right
      rw [(stands.live other inside gone).2]
      split_ifs <;> omega
  -- While somebody has arrived, somebody is missing.
  have missing : round.arrived ≠ [] → ∃ other < warps, ¬over other ∧ level other = round.number := fun some_ => by
    by_contra none
    refine stands.opened ⟨some_, fun other inside => ?_⟩
    by_contra out
    rw [not_or] at out
    have here := stands.live other inside out.1
    exact none ⟨other, inside, here.1, by rw [here.2, ite_eq_right out.2]⟩
  have value : arriveLevel warps over level warp = round.number + 1 := by
    unfold arriveLevel
    have own := (stands.live warp small alive).2
    by_cases before : warp ∈ round.arrived
    · rw [ite_eq_left before] at own
      obtain ⟨other, inside, here, low⟩ := missing (List.ne_nil_of_mem before)
      rw [ite_eq_right fun all => by have := (all other inside).resolve_left here; omega, own]
    · rw [ite_eq_right before] at own
      rw [ite_eq_left (show AllAt warps over level (level warp) from fun other inside => by rw [own]; exact least other inside), own]
  refine ⟨levels_settled (fun other inside alive' => ?_) stands.ended, levels_settled (fun other inside alive' => ?_) (fun other inside gone => ?_), value,
    fun ticket high arrived => ⟨⟨fun all => ?_, fun low other inside => (least other inside).imp_right low.trans⟩, fun low other inside here => ?_⟩⟩
  · refine ⟨(stands.live other inside alive').1, ?_⟩
    by_cases same : other = warp
    · subst same
      rw [Function.update_self, value, ite_eq_left (by simp)]
    · rw [Function.update_of_ne same, (stands.live other inside alive').2]
      simp [same]
  · simp only [List.mem_append, List.mem_singleton, not_or] at alive'
    exact ⟨not_or.mpr ⟨(stands.live other inside alive'.1).1, alive'.2⟩, (stands.live other inside alive'.1).2⟩
  · rcases List.mem_append.mp gone with old | new
    · exact .inl (stands.ended other inside old)
    · exact .inr (List.mem_singleton.mp new)
  · by_contra above
    obtain ⟨other, inside, here, low⟩ := missing (arrived (by omega))
    have := (all other inside).resolve_left here
    omega
  · have alive' : other ∉ round.ended := fun gone => here (stands.ended other inside gone)
    rw [(stands.live other inside alive').2]
    split_ifs <;> omega

/-! ### What the words count -/

/-- Close enough for the sign of a difference. -/
def Nearby (warps : Nat) (over : Nat → Prop) (level : Nat → Nat) (ticket : Nat) : Prop :=
  ∀ other < warps, ¬over other → level other < ticket + 2 ^ 30 ∧ ticket < level other + 2 ^ 30

theorem CloseTo.nearby {over : Nat → Prop} {level : Nat → Nat} {ticket ticket' : Nat} (close : CloseTo warps over level ticket)
    (low : ticket ≤ ticket') (high : ticket' ≤ ticket + 1) : Nearby warps over level ticket' := fun other inside here => by
  have := close other inside here
  omega

/-- The warp is not behind `mine`. -/
def Level (over : Nat → Nat → Prop) (level : Nat → Nat → Nat) (mine k other : Nat) : Prop := over k other ∨ mine ≤ level k other

theorem Levels.later {other a b : Nat} (levels : Levels c run g warps over level) (inside : other < warps) (before : a ≤ b)
    (holds : Level over level mine a other) : Level over level mine b other := by
  induction b, before using Nat.le_induction with
  | base => exact holds
  | succ b _ step =>
    have := levels.rises b other inside
    exact step.imp (fun gone => (levels.stays b other inside gone).1) fun enough => by omega

theorem Levels.up {other a b : Nat} (levels : Levels c run g warps over level) (inside : other < warps) (before : a ≤ b) : level a other ≤ level b other := by
  induction b, before using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ step => exact step.trans (levels.rises b other inside).1

/-- One step of a word that is even at first. -/
theorem Levels.next {k : Nat} (levels : Levels c run g warps over level) (inside : warp < warps) (here : ¬over k warp) :
    (c.word (run (k + 1)) g warp = c.word (run k) g warp → ¬over (k + 1) warp ∧ level (k + 1) warp = level k warp) ∧
    (c.word (run (k + 1)) g warp = (c.word (run k) g warp + 2) % 2 ^ 32 → ¬over (k + 1) warp ∧ level (k + 1) warp = level k warp + 1) ∧
    (c.word (run (k + 1)) g warp = (c.word (run k) g warp + 1) % 2 ^ 32 → over (k + 1) warp ∧ level (k + 1) warp = level k warp) := by
  have old := levels.live k warp inside here
  have rises := levels.rises k warp inside
  by_cases gone : over (k + 1) warp
  · have new := levels.ended (k + 1) warp inside gone
    rw [old, new]
    exact ⟨fun _ => by omega, fun _ => by omega, fun _ => ⟨gone, by omega⟩⟩
  · have new := levels.live (k + 1) warp inside gone
    rw [old, new]
    exact ⟨fun _ => ⟨gone, by omega⟩, fun _ => ⟨gone, by omega⟩, fun _ => by omega⟩

/-- As long as the word stays, so does its number. -/
theorem Levels.still {a b : Nat} (levels : Levels c run g warps over level) (inside : warp < warps) (here : ¬over a warp) (before : a ≤ b)
    (same : ∀ j, a ≤ j → j ≤ b → c.word (run j) g warp = c.word (run a) g warp) : ¬over b warp ∧ level b warp = level a warp := by
  induction b, before using Nat.le_induction with
  | base => exact ⟨here, rfl⟩
  | succ b after step =>
    have old := step fun j low high => same j low (by omega)
    have new := (levels.next inside old.1).1 ((same (b + 1) (by omega) le_rfl).trans (same b after (by omega)).symm)
    exact ⟨new.1, new.2.trans old.2⟩

/-! ### The code -/

theorem read_word (m : Machine Group waves) (warp : Nat) : ((m.memory g c.space).read (c.place warp)).toNat = c.word m g warp := rfl

/-- The sign of what `gap` computes. -/
theorem gap_sign {v m : Word} {number ticket : Nat} {gone : Prop} (ended : gone → v.toNat = (2 * number + 1) % 2 ^ 32)
    (live : ¬gone → v.toNat = 2 * number % 2 ^ 32) (own : m.toNat = 2 * ticket % 2 ^ 32)
    (near : ¬gone → number < ticket + 2 ^ 30 ∧ ticket < number + 2 ^ 30) :
    ((v - m) &&& ((v &&& 1#32) - 1#32)).slt 0#32 = true ↔ ¬gone ∧ number < ticket := by
  have bit : (v &&& 1#32).toNat = v.toNat % 2 := by
    rw [BitVec.toNat_and]
    exact Nat.and_one_is_mod _
  by_cases over : gone
  · have one : v &&& 1#32 = 1#32 := BitVec.eq_of_toNat_eq (by rw [bit, ended over, BitVec.toNat_ofNat]; omega)
    rw [one, BitVec.sub_self, BitVec.and_zero]
    simp [over]
  · have zero_ : v &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by rw [bit, live over, BitVec.toNat_ofNat]; omega)
    have ones : (0#32 - 1#32 : Word) = BitVec.allOnes 32 := by decide
    rw [zero_, ones, BitVec.and_allOnes, WordRegs.behind_iff (a := 2 * number) (b := 2 * ticket) (live over) own
      (by have := near over; unfold NearCount; omega)]
    simp only [over, not_false_eq_true, true_and]
    omega

theorem gap_run (apart : c.Apart) (r : Regs) : ∃ r', Run c.gap r r' ∧
    r'.sgpr c.t = (r.sgpr c.t - r.sgpr c.want) &&& ((r.sgpr c.t &&& 1#32) - 1#32) ∧ Keeps r r' [] [c.flag, c.t] := by
  have scalars := apart.scalars
  simp only [WarpRegs.scalar, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at scalars
  obtain ⟨⟨wt, wl, wf⟩, ⟨tl, tf⟩, lf⟩ := scalars
  obtain ⟨r₁, run₁, v₁, k₁⟩ := scalar_step .andB32 c.flag (.reg c.t) (.lit 1) r
  obtain ⟨r₂, run₂, v₂, k₂⟩ := scalar_step .subU32 c.flag (.reg c.flag) (.lit 1) r₁
  obtain ⟨r₃, run₃, v₃, k₃⟩ := scalar_step .subU32 c.t (.reg c.t) (.reg c.want) r₂
  obtain ⟨r₄, run₄, v₄, k₄⟩ := scalar_step .andB32 c.t (.reg c.t) (.reg c.flag) r₃
  refine ⟨r₄, ((run₁.append run₂).append run₃).append run₄, ?_, (((k₁.append k₂).append k₃).append k₄).mono (by simp) (by intro x; simp)⟩
  have a₁ : r₁.sgpr c.flag = r.sgpr c.t &&& 1#32 := v₁
  have a₂ : r₂.sgpr c.flag = r₁.sgpr c.flag - 1#32 := v₂
  have a₃ : r₃.sgpr c.t = r₂.sgpr c.t - r₂.sgpr c.want := v₃
  have a₄ : r₄.sgpr c.t = r₃.sgpr c.t &&& r₃.sgpr c.flag := v₄
  rw [a₄, a₃, k₃.2 _ (by simpa using Ne.symm tf), a₂, a₁, k₂.2 _ (by simpa using tf), k₁.2 _ (by simpa using tf), k₂.2 _ (by simpa using wf),
    k₁.2 _ (by simpa using wf)]

theorem place_fits {other : Nat} (c : WarpRegs) (inside : other < warps) (bound : c.place warps ≤ c.room) : WordRegs.Fits c.space (c.place other) := by
  have less : c.place other < c.room := by
    unfold WarpRegs.place at *
    omega
  unfold WarpRegs.room at less
  exact less

/-- Nothing changes in memory in step `s`. -/
def Quiet' (run : Nat → Machine Group waves) (s : Nat) : Prop := (run (s + 1)).lds = (run s).lds ∧ (run (s + 1)).global = (run s).global

theorem sees {other pc stop k : Nat} (apart : c.Apart) (inside : other < warps) (bound : c.place warps ≤ c.room) (levels : known → Levels c run g warps over level)
    (clean : ∀ other < warps, Clean run 0 c.space (c.place other))
    (placed : PlacedAt program pc (c.see other) stop) (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live own g i run k)
    (rests : Rests g i pc (run k)) (ready : c.toWordRegs.Ready ((run k).wave g i).regs lane)
    (want : known → (((run k).wave g i).regs.sgpr c.want).toNat = 2 * mine % 2 ^ 32)
    (near : known → ∀ j, k ≤ j → live j → Nearby warps (over j) (level j) mine) :
    Course program g i run k stop (fun m => Stay live own g run k m) ends fun m => Rests g i stop (run m) ∧ Stay live own g run k m ∧
      Keeps ((run k).wave g i).regs ((run m).wave g i).regs [c.addr, c.addr + 1, c.value] [c.t, c.flag] ∧
      ∃ s, k ≤ s ∧ s < m ∧ Quiet' run s ∧
        (known → live s → ((((run m).wave g i).regs.sgpr c.t).slt 0#32 = true ↔ ¬over s other ∧ level s other < mine)) := by
  have fits : WordRegs.Fits c.space (c.place other) := place_fits c inside bound
  have scalars := apart.scalars
  simp only [WarpRegs.scalar, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at scalars
  obtain ⟨middle, load, line⟩ := placed.split
  have low := line.rises
  have all : ∀ m t, k < t ∧ t < m ∧ Stay live own g run k t ∧ Stay live own g run (t + 1) m ∧
      WordStep g c.space (c.place other) (AtomicOp.add.eval (((run t).memory g c.space).read (c.place other)) 0 0) (run t) (run (t + 1)) →
      Quiet' run t ∧ Stay live own g run k m := fun m t ⟨_, _, first, last, step⟩ => by
    rw [show AtomicOp.add.eval (((run t).memory g c.space).read (c.place other)) 0 0 = ((run t).memory g c.space).read (c.place other) from BitVec.add_zero _] at step
    exact ⟨⟨step.still.1, step.still.2⟩, (first.next fun _ => step.quiet).trans last⟩
  refine Course.append ((WordRegs.acts (op := .add) (dst := some c.value) (data := c.blank) apart.words fits load steps alone rests ready ready.blank
    apart.words.blank (by decide)
    ((clean other inside).later (Nat.zero_le _))).weaken (fun _ _ there => there) fun m _ there => there.elim id fun ⟨t, done⟩ => (all m t done).2) low fun k₁ after₁ there => ?_
  obtain ⟨rests₁, keeps₁, s, done, value⟩ := there
  obtain ⟨quiet, kept₁⟩ := all k₁ s done
  have value := value _ rfl
  have ready₁ := ready.keep apart.words keeps₁ (by clear * -; intro x; simp [WordRegs.vector]) (by simp)
  obtain ⟨r₁, run₁, number, keeps₂⟩ := lane_step c.t c.value ((run k₁).wave g i).regs lane ready₁.one
  obtain ⟨r₂, run₂, sign, keeps₃⟩ := gap_run apart r₁
  refine (Course.line (run₁.append run₂) steps (alone.later after₁) line rests₁ rfl).weaken (fun m after₂ there => ?_) fun _ _ kept => kept₁.trans kept
  obtain ⟨rests₂, regs₂, kept₂⟩ := there
  rw [← regs₂] at sign keeps₃
  refine ⟨rests₂, kept₁.trans kept₂, ((keeps₁.append keeps₂).append keeps₃).mono (by clear * -; intro x; simp) (by clear * -; intro x; simp; tauto),
    s, done.1.le, by have := done.2.1; omega, quiet, fun is here => ?_⟩
  have word : r₁.sgpr c.t = ((run s).memory g c.space).read (c.place other) := number.trans value
  rw [sign, word]
  refine gap_sign (gone := over s other) ((levels is).ended s other inside) ((levels is).live s other inside) ?_ (near is s done.1.le here other inside)
  rw [keeps₂.2 _ (by simpa using scalars.1.1), keeps₁.2 _ (by simp)]
  exact want is

/-- What `low` says at step `m` after looks at the warps below `n`. -/
def Found (run : Nat → Machine Group waves) (warps : Nat) (over : Nat → Nat → Prop) (level : Nat → Nat → Nat) (mine k m n : Nat) (low : Word) : Prop :=
  (low.slt 0#32 = true ∧ ∃ s other, k ≤ s ∧ s < m ∧ Quiet' run s ∧ other < warps ∧ ¬over s other ∧ level s other < mine) ∨
    (low.slt 0#32 = false ∧ ∀ other < n, Level over level mine m other)

theorem scans {pc k : Nat} (apart : c.Apart) (bound : c.place warps ≤ c.room) (levels : known → Levels c run g warps over level)
    (clean : ∀ other < warps, Clean run 0 c.space (c.place other))
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live own g i run k)
    (rests : Rests g i pc (run k)) (ready : c.toWordRegs.Ready ((run k).wave g i).regs lane)
    (want : known → (((run k).wave g i).regs.sgpr c.want).toNat = 2 * mine % 2 ^ 32) (begin' : ((run k).wave g i).regs.sgpr c.low = 0)
    (near : known → ∀ j, k ≤ j → live j → Nearby warps (over j) (level j) mine) :
    ∀ n ≤ warps, ∀ stop, PlacedAt program pc (c.scan n) stop →
      Course program g i run k stop (fun m => Stay live own g run k m) ends fun m => Rests g i stop (run m) ∧ Stay live own g run k m ∧
        Keeps ((run k).wave g i).regs ((run m).wave g i).regs [c.addr, c.addr + 1, c.value] [c.t, c.low, c.flag] ∧
        (known → Lives live k m → Found run warps over level mine k m n (((run m).wave g i).regs.sgpr c.low)) := by
  have scalars := apart.scalars
  simp only [WarpRegs.scalar, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at scalars
  obtain ⟨⟨wt, wl, wf⟩, ⟨tl, tf⟩, lf⟩ := scalars
  have below : ∀ index ∈ [c.t, c.low, c.flag], index < execReg := fun index member => apart.below index (by simp [WarpRegs.scalar] at member ⊢; tauto)
  intro n
  induction n with
  | zero =>
    intro _ stop placed
    cases placed
    have done : Rests g i pc (run k) ∧ Stay live own g run k k ∧
        Keeps ((run k).wave g i).regs ((run k).wave g i).regs [c.addr, c.addr + 1, c.value] [c.t, c.low, c.flag] ∧
        (known → Lives live k k → Found run warps over level mine k k 0 (((run k).wave g i).regs.sgpr c.low)) :=
      ⟨rests, .self _, (Keeps.refl _).mono (by simp) (by simp), fun _ _ => .inr ⟨by rw [begin']; decide, fun _ never => absurd never (Nat.not_lt_zero _)⟩⟩
    exact ⟨fun m later => .inl ⟨k, le_rfl, later, done⟩, fun _ _ => ⟨k, le_rfl, done⟩⟩
  | succ n ih =>
    intro few stop placed
    unfold WarpRegs.scan at placed
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at placed
    obtain ⟨middle, first, placed⟩ := placed.split
    obtain ⟨middle', see, line⟩ := placed.split
    have high := see.rises
    have high' := line.rises
    refine Course.append (ih (by omega) middle first) (by omega) fun k₁ after₁ there => ?_
    obtain ⟨rests₁, kept₁, keeps₁, found₁⟩ := there
    have ready₁ := ready.keep apart.words keeps₁ (by clear * -; intro x; simp [WordRegs.vector]) below
    refine Course.append ((sees (known := known) (mine := mine) apart (show n < warps by omega) bound levels clean see steps (alone.later after₁) rests₁ ready₁
      (fun is => by rw [keeps₁.2 _ (by simp [wt, wl, wf])]; exact want is) fun is j from_ => near is j (after₁.trans from_)).weaken (fun _ _ there => there)
        fun _ _ kept => kept₁.trans kept) (by omega) fun k₂ after₂ there => ?_
    obtain ⟨rests₂, kept₂, keeps₂, s, from_, before, quiet, sign⟩ := there
    obtain ⟨r, run₃, value, keeps₃⟩ := scalar_step .orB32 c.low (.reg c.low) (.reg c.t) ((run k₂).wave g i).regs
    refine (Course.line run₃ steps (alone.later (by omega)) line rests₂ rfl).weaken (fun m after₃ there => ?_) fun _ _ kept => (kept₁.trans kept₂).trans kept
    obtain ⟨rests₃, regs₃, kept₃⟩ := there
    rw [← regs₃] at value keeps₃
    refine ⟨rests₃, (kept₁.trans kept₂).trans kept₃, ((keeps₁.append keeps₂).append keeps₃).mono (by clear * -; intro x; simp; tauto) (by clear * -; intro x; simp; tauto),
      fun is lives => ?_⟩
    have value' : ((run m).wave g i).regs.sgpr c.low = ((run k₁).wave g i).regs.sgpr c.low ||| ((run k₂).wave g i).regs.sgpr c.t := by
      rw [← keeps₂.2 c.low (by simp [Ne.symm tl, lf])]
      exact value
    have sign := sign is (lives s (by omega) (by omega))
    have either : (((run m).wave g i).regs.sgpr c.low).slt 0#32 =
        ((((run k₁).wave g i).regs.sgpr c.low).slt 0#32 || (((run k₂).wave g i).regs.sgpr c.t).slt 0#32) := by
      rw [value', BitVec.slt_zero_eq_msb, BitVec.slt_zero_eq_msb, BitVec.slt_zero_eq_msb, BitVec.msb_or]
    unfold Found
    rw [either]
    rcases found₁ is (lives.part le_rfl (by omega)) with ⟨negative, s', other, low', high'', rest⟩ | ⟨positive, all⟩
    · exact .inl ⟨by rw [negative, Bool.true_or], s', other, low', by omega, rest⟩
    · rw [positive, Bool.false_or]
      cases behind : (((run k₂).wave g i).regs.sgpr c.t).slt 0#32 with
      | true => exact .inl ⟨rfl, s, n, by omega, by omega, quiet, by omega, sign.mp behind⟩
      | false =>
        refine .inr ⟨rfl, fun other small => ?_⟩
        rcases Nat.lt_or_ge other n with old | new
        · exact (levels is).later (by omega) (by omega) (all other old)
        · cases (by omega : other = n)
          refine (levels is).later (by omega) (show s ≤ m by omega) ?_
          by_contra not
          rw [Level, not_or, Nat.not_le] at not
          exact absurd (sign.mpr not) (by rw [behind]; decide)

/-- The word of the warp. -/
abbrev Mine (c : WarpRegs) (warp : Nat) : Space → Nat → Prop := WordAt c.space (c.place warp)

theorem mine_owns : Owns (Mine c warp) c.space (c.place warp) := fun x small => ⟨rfl, by omega, by omega⟩

theorem stay_word {a b : Nat} (stay : Stay live (Mine c warp) g run a b) (lives : Lives live a b) :
    ∀ j, a ≤ j → j ≤ b → c.word (run j) g warp = c.word (run a) g warp := fun j low high =>
  congrArg BitVec.toNat (stay.read (space := c.space) mine_owns low high (lives.part le_rfl high))

/-- The end of the arrival: 0 or 2 is added to the word, in one step `t`. -/
theorem counts {pc stop k : Nat} (apart : c.Apart) (fits : WordRegs.Fits c.space (c.place warp)) (placed : PlacedAt program pc (c.count warp) stop)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live own g i run k)
    (rests : Rests g i pc (run k)) (ready : c.toWordRegs.Ready ((run k).wave g i).regs lane)
    (clean : Clean run k c.space (c.place warp)) :
    let more : Word := if (((run k).wave g i).regs.sgpr c.low).slt 0#32 then 0#32 else 2#32
    let Done (m t : Nat) : Prop := k ≤ t ∧ t < m ∧ Stay live own g run k t ∧ Stay live own g run (t + 1) m ∧
      WordStep g c.space (c.place warp) (((run t).memory g c.space).read (c.place warp) + more) (run t) (run (t + 1))
    Course program g i run k stop (fun m => Stay live own g run k m ∨ ∃ t, Done m t) ends fun m => Rests g i stop (run m) ∧ c.Kept ((run k).wave g i).regs ((run m).wave g i).regs ∧
      ((run m).wave g i).regs.sgpr c.want = ((run k).wave g i).regs.sgpr c.want + more ∧
      ∃ t, Done m t := by
  intro more Done
  have scalars := apart.scalars
  simp only [WarpRegs.scalar, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at scalars
  obtain ⟨⟨wt, wl, wf⟩, ⟨tl, tf⟩, lf⟩ := scalars
  have value_ := apart.words.value
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at value_
  obtain ⟨p₄, line, act⟩ := placed.split
  have high := act.rises
  obtain ⟨r₅, run₅, flag, keeps₅⟩ := scalar_compare .ltI32 (.reg c.low) (.lit 0) ((run k).wave g i).regs
  obtain ⟨r₆, run₆, select, keeps₆⟩ := scalar_select c.t (.lit 0) (.lit 2) r₅
  obtain ⟨r₇, run₇, want₇, keeps₇⟩ := scalar_step .addU32 c.want (.reg c.want) (.reg c.t) r₆
  obtain ⟨r₈, run₈, data, keeps₈⟩ := mov_scalar c.value c.t r₇
  have more' : r₆.sgpr c.t = more := by
    rw [select, flag]
    rfl
  have belowT : ∀ index ∈ ([] ++ [c.t]) ++ [c.want], index < execReg := fun index member => apart.below index (by simp [WarpRegs.scalar] at member ⊢; tauto)
  have single₇ : Single r₇ lane := Single.keep ⟨ready.one⟩ ((keeps₅.append keeps₆).append keeps₇) belowT
  refine Course.append ((Course.line (((run₅.append run₆).append run₇).append run₈) steps alone line rests rfl).weaken (fun _ _ there => there) fun _ _ kept => .inl kept)
    high fun k₄ after₄ there => ?_
  obtain ⟨rests₄, regs₄, kept₄⟩ := there
  rw [← regs₄] at data keeps₈
  have keeps₈' := ((keeps₅.append keeps₆).append keeps₇).append keeps₈
  have ready₄ := ready.keep apart.words keeps₈' (by clear * -; intro x; simp [WordRegs.vector]; tauto) (by simpa using belowT)
  have data' : LaneIs ((run k₄).wave g i).regs c.value lane more := by
    unfold LaneIs
    rw [single₇.writes data, keeps₇.2 _ (by simpa using Ne.symm wt)]
    exact more'
  refine (WordRegs.acts (space := c.space) (op := .add) (dst := none) (data := c.value) apart.words fits act steps (alone.later after₄) rests₄ ready₄ data'
    (by simpa using value_.2) (by decide)
    (clean.later after₄)).weaken (fun m after₅ there => ?_) fun _ _ there =>
      there.elim (fun kept => .inl (kept₄.trans kept)) fun ⟨t, from₅, before₅, first₅, last₅, step⟩ => .inr ⟨t, by omega, before₅, kept₄.trans first₅, last₅, step⟩
  obtain ⟨rests₅, keeps₉, t, ⟨from₅, before₅, first₅, last₅, step⟩, -⟩ := there
  refine ⟨rests₅, (keeps₈'.append keeps₉).mono (by clear * -; intro x; simp; tauto) (by clear * -; intro x; simp [WarpRegs.scalar]; tauto), ?_,
    t, by omega, before₅, kept₄.trans first₅, last₅, step⟩
  rw [keeps₉.2 _ (by simp), keeps₈.2 _ (by simp), want₇]
  change r₆.sgpr c.want + r₆.sgpr c.t = _
  rw [more', keeps₆.2 _ (by simpa using wt), keeps₅.2 _ (by simp)]

/-- The arrival of the warp from what its code has done: looks between `k₂` and `k₃`, and the step `t` that changes the word. -/
theorem arrived {k k₂ k₃ t m : Nat} (inside : warp < warps) (levels : Levels c run g warps over level) (here : ¬over k warp) (lives : Lives live k m)
    (after₂ : k ≤ k₂) (from₅ : k₃ ≤ t) (before₅ : t < m) (kept₃ : Stay live (Mine c warp) g run k k₃) (before : Stay live (Mine c warp) g run k t)
    (last₅ : Stay live (Mine c warp) g run (t + 1) m) (want₃ : (((run k₃).wave g i).regs.sgpr c.want).toNat = 2 * level k warp % 2 ^ 32)
    (want₅ : ((run m).wave g i).regs.sgpr c.want =
      ((run k₃).wave g i).regs.sgpr c.want + if (((run k₃).wave g i).regs.sgpr c.low).slt 0#32 then 0#32 else 2#32)
    (step : WordStep g c.space (c.place warp) (((run t).memory g c.space).read (c.place warp) +
      if (((run k₃).wave g i).regs.sgpr c.low).slt 0#32 then 0#32 else 2#32) (run t) (run (t + 1)))
    (found : Found run warps over level (level k warp) k₂ k₃ warps (((run k₃).wave g i).regs.sgpr c.low)) :
    (((run m).wave g i).regs.sgpr c.want).toNat = 2 * level m warp % 2 ^ 32 ∧
      ∃ t, k ≤ t ∧ t < m ∧ level t warp = level k warp ∧ WarpArrives c run g warps warp over level t ∧ level m warp = level (t + 1) warp := by
  have old := levels.still inside here before.le (stay_word before (lives.part le_rfl (by omega)))
  have after' : ¬over (t + 1) warp → ¬over m warp ∧ level m warp = level (t + 1) warp := fun alive =>
    levels.still inside alive (by omega) (stay_word last₅ (lives.part (by have := before.le; omega) le_rfl))
  have low₃ := kept₃.le
  rcases found with ⟨negative, s', other, low', high', quiet, small, behind⟩ | ⟨positive, all⟩
  · -- A warp was behind at step `s'`, so the word stays.
    rw [negative, ite_eq_left rfl] at want₅ step
    have same : c.word (run (t + 1)) g warp = c.word (run t) g warp := by
      refine (congrArg BitVec.toNat step.place.1).trans ?_
      exact congrArg BitVec.toNat (BitVec.add_zero _)
    have next := (levels.next inside old.1).1 same
    have last := after' next.1
    have at_ := levels.still inside here (show k ≤ s' by omega) fun j low high =>
      stay_word kept₃ (lives.part le_rfl (by omega)) j low (by omega)
    have at_' := levels.still inside here (show k ≤ s' + 1 by omega) fun j low high =>
      stay_word kept₃ (lives.part le_rfl (by omega)) j low (by omega)
    have still : ∀ space, (run (s' + 1)).memory g space = (run s').memory g space := fun space => by
      cases space
      · exact quiet.2
      · exact congrFun quiet.1 g
    refine ⟨?_, s', by omega, by omega, at_.2, ⟨?_, ⟨at_.1, at_'.1⟩, fun byte _ => congrFun (still _) byte, fun space _ => still space, fun h _ => by rw [quiet.1]⟩, ?_⟩
    · rw [want₅, last.2, next.2, old.2, ← want₃]
      exact congrArg BitVec.toNat (BitVec.add_zero _)
    · unfold arriveLevel
      rw [at_'.2, at_.2, ite_eq_right]
      intro all
      have := (all other small).resolve_left behind.1
      omega
    · rw [last.2, next.2, old.2, at_'.2]
  · rw [positive] at want₅ step
    simp only [Bool.false_eq_true, ite_false] at want₅ step
    have same : c.word (run (t + 1)) g warp = (c.word (run t) g warp + 2) % 2 ^ 32 := (congrArg BitVec.toNat step.place.1).trans (BitVec.toNat_add ..)
    have next := (levels.next inside old.1).2.1 same
    have last := after' next.1
    refine ⟨?_, t, by omega, before₅, old.2, ⟨?_, ⟨old.1, next.1⟩, step.place.2, step.other, step.groups⟩, last.2⟩
    · rw [want₅, last.2, next.2, old.2, BitVec.toNat_add, want₃]
      change (_ + 2) % 2 ^ 32 = _
      omega
    · unfold arriveLevel
      rw [next.2, old.2, ite_eq_left]
      exact fun other small => levels.later small (by omega) (all other small)

/-- The warp takes its own word. -/
theorem begins {pc stop k : Nat} (apart : c.Apart) (inside : warp < warps) (fits : WordRegs.Fits c.space (c.place warp))
    (levels : known → Levels c run g warps over level)
    (clean : ∀ other < warps, Clean run 0 c.space (c.place other))
    (placed : PlacedAt program pc (c.load c.space (c.place warp) ++ [.readfirstlane c.want c.value, .smov c.low (.lit 0)]) stop)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live (Mine c warp) g i run k)
    (rests : Rests g i pc (run k)) (ready : c.toWordRegs.Ready ((run k).wave g i).regs lane) (here : known → ¬over k warp) :
    Course program g i run k stop (fun m => Stay live (Mine c warp) g run k m) ends fun m => Rests g i stop (run m) ∧ Stay live (Mine c warp) g run k m ∧
      Keeps ((run k).wave g i).regs ((run m).wave g i).regs c.vector [c.want, c.low] ∧ ((run m).wave g i).regs.sgpr c.low = 0 ∧
      (known → Lives live k m → (((run m).wave g i).regs.sgpr c.want).toNat = 2 * level k warp % 2 ^ 32) := by
  have scalars := apart.scalars
  simp only [WarpRegs.scalar, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at scalars
  obtain ⟨p₁, load, take⟩ := placed.split
  have high := take.rises
  refine Course.append ((WordRegs.loads apart.words fits load steps alone rests ready
    ((clean warp inside).later (Nat.zero_le _))).weaken (fun _ _ there => there) fun _ _ kept => kept) high
    fun k₁ after₁ there => ?_
  obtain ⟨rests₁, keeps₁, kept₁, s, from₁, before₁, first, value⟩ := there
  have ready₁ := ready.keep apart.words keeps₁ (List.Subset.refl _) (by simp)
  obtain ⟨r₂, run₂, number, keeps₂⟩ := lane_step c.want c.value ((run k₁).wave g i).regs lane ready₁.one
  have number : r₂.sgpr c.want = ((run s).memory g c.space).read (c.place warp) := number.trans value
  clear value
  obtain ⟨r₃, run₃, blank, keeps₃⟩ := smov_step c.low (.lit 0) r₂
  refine (Course.line (run₂.append run₃) steps (alone.later after₁) take rests₁ rfl).weaken (fun m after₂ there => ?_) fun _ _ kept => kept₁.trans kept
  obtain ⟨rests₂, regs₂, kept₂⟩ := there
  rw [← regs₂] at blank keeps₃
  refine ⟨rests₂, kept₁.trans kept₂, (keeps₁.append (keeps₂.append keeps₃)).mono (by simp) (by simp), blank, fun is lives => ?_⟩
  rw [keeps₃.2 _ (by simpa using scalars.1.2.1), number, read_word]
  exact (stay_word first (lives.part le_rfl (by omega)) s (by omega) le_rfl).trans ((levels is).live k warp inside (here is))

theorem arrives_course {pc stop k : Nat} (apart : c.Apart) (inside : warp < warps) (bound : c.place warps ≤ c.room)
    (levels : Levels c run g warps over level) (placed : PlacedAt program pc (c.arrive warps warp) stop)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live (Mine c warp) g i run k)
    (rests : Rests g i pc (run k)) (ready : c.toWordRegs.Ready ((run k).wave g i).regs lane) (here : ¬over k warp)
    (near : ∀ j, k ≤ j → live j → Nearby warps (over j) (level j) (level k warp)) :
    Course program g i run k stop (fun _ => True) ends fun m => Rests g i stop (run m) ∧ c.Kept ((run k).wave g i).regs ((run m).wave g i).regs ∧
      (Lives live k m → (((run m).wave g i).regs.sgpr c.want).toNat = 2 * level m warp % 2 ^ 32 ∧
        ∃ t, k ≤ t ∧ t < m ∧ level t warp = level k warp ∧ WarpArrives c run g warps warp over level t ∧ level m warp = level (t + 1) warp) := by
  have fits : WordRegs.Fits c.space (c.place warp) := place_fits c inside bound
  have belowW : ∀ index ∈ [c.want, c.low], index < execReg := fun index member => apart.below index (by simp [WarpRegs.scalar] at member ⊢; tauto)
  have belowS : ∀ index ∈ [c.t, c.low, c.flag], index < execReg := fun index member => apart.below index (by simp [WarpRegs.scalar] at member ⊢; tauto)
  have wantKept : c.want ∉ [c.t, c.low, c.flag] := (List.nodup_cons.mp apart.scalars).1
  have sub : c.vector ⊆ [c.addr, c.addr + 1, c.value] ∧ [c.addr, c.addr + 1, c.value] ⊆ c.vector := ⟨List.Subset.refl _, List.Subset.refl _⟩
  have vregs : (c.vector ++ [c.addr, c.addr + 1, c.value]) ++ [c.addr, c.addr + 1, c.value] ⊆ [c.addr, c.addr + 1, c.value] :=
    List.append_subset.mpr ⟨List.append_subset.mpr ⟨sub.1, List.Subset.refl _⟩, List.Subset.refl _⟩
  have sregs : ([c.want, c.low] ++ [c.t, c.low, c.flag]) ++ c.scalar ⊆ c.scalar := by
    clear * -
    intro x
    simp only [WarpRegs.scalar, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
    tauto
  obtain ⟨p₁, load, placed⟩ := placed.split
  obtain ⟨p₂, take, placed⟩ := placed.split
  obtain ⟨p₃, scan, placed⟩ := placed.split
  have h₂ := scan.rises
  have h₃ := placed.rises
  have first := (begins (known := True) (ends := ends) apart inside fits (fun _ => levels) levels.clean (load.join take) steps alone rests ready fun _ => here).weaken
    (during' := fun _ => True) (fun _ _ there => there) fun _ _ _ => trivial
  refine Course.append first (h₂.trans h₃) fun k₂ after₂ there => ?_
  obtain ⟨rests₂, kept₂, keeps₁, blank, want₂⟩ := there
  have ready₂ := ready.keep apart.words keeps₁ (List.Subset.refl _) belowW
  have second := scans (ends := ends) (known := Lives live k k₂) (mine := level k warp) apart bound (fun _ => levels) levels.clean steps (alone.later after₂) rests₂ ready₂ (want₂ trivial) blank
    (fun _ _ from_ => near _ (after₂.trans from_)) warps le_rfl p₃ scan
  refine Course.append (second.weaken (fun _ _ there => there) fun _ _ _ => trivial) h₃ fun k₃ after₃ there => ?_
  obtain ⟨rests₃, kept₃, keeps₄, found⟩ := there
  have kept₃ := kept₂.trans kept₃
  have ready₃ := ready₂.keep apart.words keeps₄ sub.2 belowS
  have third := counts (ends := ends) apart fits placed steps (alone.later (after₂.trans after₃)) rests₃ ready₃
    ((levels.clean warp inside).later (Nat.zero_le _))
  refine third.weaken (fun m after₅ there => ?_) fun _ _ _ => trivial
  obtain ⟨rests₅, keeps₉, want₅, t, from₅, before₅, first₅, last₅, step⟩ := there
  refine ⟨rests₅, ((keeps₁.append keeps₄).append keeps₉).mono vregs sregs, fun lives => ?_⟩
  have want₃ : (((run k₃).wave g i).regs.sgpr c.want).toNat = 2 * level k warp % 2 ^ 32 := by
    rw [keeps₄.2 _ wantKept]
    exact want₂ trivial (lives.part le_rfl (by omega))
  exact arrived inside levels here lives after₂ from₅ before₅ kept₃ (kept₃.trans first₅) last₅ want₃ want₅ step
    (found (lives.part le_rfl (by omega)) (lives.part after₂ (by omega)))

theorem arrive_code_expected : ArriveCodeExpected Group waves := by
  intro program g i run c over level warps warp from' pc stop lane apart positive inside bound placed steps levels rests ready here rules past
  have course := Course.strip (during := fun _ => True) (ends := True) positive ((arrives_course (ends := True) apart inside bound levels placed steps
    (fun j after same live => (rules j after live).2 same) rests ready here fun j after live => (rules j after live).1.nearby le_rfl (Nat.le_succ _)).weaken
      (goal' := fun m => Rests g i stop (run m) ∧ (Lives (NotYet g i run from' stop) from' m → past m))
      (fun m _ there => ⟨there.1, fun lives => ⟨there.1, there.2.1, there.2.2 lives⟩⟩) (fun _ _ _ _ => trivial) fun _ => trivial)
  refine ⟨fun n after => (course.safe n after).imp (fun ⟨b, _, before, there⟩ => ⟨b, before, there.2⟩) fun inside => inside.1.1, fun fair => ?_⟩
  obtain ⟨b, -, there⟩ := course.fair fair trivial
  exact ⟨b, there.2⟩

theorem leave_code_expected : LeaveCodeExpected Group waves := by
  intro program g i run c over level warps warp from' pc stop lane apart positive inside bound placed steps levels rests ready here rules past
  have fits : WordRegs.Fits c.space (c.place warp) := place_fits c inside bound
  have value_ := apart.words.value
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at value_
  obtain ⟨middle, line, act⟩ := placed.split
  have high := act.rises
  obtain ⟨r, run₁, data, keeps⟩ := mov_literal c.value 1 ((run from').wave g i).regs
  have data := Single.writes ⟨ready.one⟩ data
  have alone : Alone (NotYet g i run from' stop) (Mine c warp) g i run from' := fun j after same live => rules j after live same
  have course := Course.strip (during := fun _ => True) (goal := past) (ends := True) positive
    ((Course.append (high' := stop) (during := fun _ => True) (ends := True) (goal := fun m => Rests g i stop (run m) ∧ (Lives (NotYet g i run from' stop) from' m → past m))
      ((Course.line run₁ steps alone line rests rfl).weaken (fun _ _ there => there) fun _ _ _ => trivial) high fun k₁ after₁ there => by
        obtain ⟨rests₁, regs₁, kept₁⟩ := there
        rw [← regs₁] at data keeps
        have ready₁ := ready.keep apart.words keeps (by simp [WordRegs.vector]) (by simp)
        refine (WordRegs.acts (space := c.space) (op := .or) (dst := none) (data := c.value) apart.words fits act steps (alone.later after₁) rests₁ ready₁ data
          (by simpa using value_.2) (by decide)
    ((levels.clean warp inside).later (Nat.zero_le _))).weaken (fun m after₂ there => ?_) fun _ _ _ => trivial
        obtain ⟨rests₂, -, t, ⟨from₂, before₂, first₂, -, step⟩, -⟩ := there
        refine ⟨rests₂, fun lives => ⟨rests₂, t, by omega, before₂, ?_⟩⟩
        have old := levels.still inside here (by omega) (stay_word (kept₁.trans first₂) (lives.part le_rfl (by omega)))
        have even := levels.live t warp inside old.1
        have same : c.word (run (t + 1)) g warp = (c.word (run t) g warp + 1) % 2 ^ 32 := by
          refine (congrArg BitVec.toNat step.place.1).trans ?_
          change (((run t).memory g c.space).read (c.place warp) ||| 1#32).toNat = _
          have bits : ((run t).memory g c.space).read (c.place warp) &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by
            rw [BitVec.toNat_and, read_word, even, show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod]
            change _ = 0
            omega)
          rw [← BitVec.add_eq_or_of_and_eq_zero _ _ bits, BitVec.toNat_add]
          rfl
        have next := (levels.next inside old.1).2.2 same
        exact ⟨next.1, next.2.trans old.2, step.place.2, step.other, step.groups⟩).weaken (fun _ _ there => there) (fun _ _ _ _ => trivial) fun _ => trivial)
  refine ⟨fun n after => (course.safe n after).imp (fun ⟨b, _, before, there⟩ => ⟨b, before, there.2⟩) fun inside => inside.1.1, fun fair => ?_⟩
  obtain ⟨b, -, there⟩ := course.fair fair trivial
  exact ⟨b, there.2⟩

theorem waits_rise : ∀ (rest : List Nat) (pc stop : Nat), c.Waits program rest pc stop → pc ≤ stop
  | [], _, _, rfl => le_rfl
  | _ :: rest, _, _, ⟨_, ⟨_, _, _, body, _, _, rfl⟩, later⟩ => by
    have := waits_rise rest _ _ later
    have := body.rises
    omega

theorem waits {ticket : Nat} (apart : c.Apart) (bound : c.place warps ≤ c.room) (levels : Levels c run g warps over level)
    (steps : ∀ k, (run k).Step program (run (k + 1))) :
    ∀ (rest : List Nat), (∀ other ∈ rest, other < warps) → ∀ (known : Prop) (k pc stop : Nat), Alone live own g i run k → c.Waits program rest pc stop →
      Rests g i pc (run k) → c.toWordRegs.Ready ((run k).wave g i).regs lane →
      (known → (((run k).wave g i).regs.sgpr c.want).toNat = 2 * ticket % 2 ^ 32) →
      (known → ∀ j, k ≤ j → live j → Nearby warps (over j) (level j) ticket) →
      Course program g i run k stop (fun m => Stay live own g run k m)
        (known ∧ ∃ reached, ∀ j, reached ≤ j → live j ∧ AllAt warps (over j) (level j) ticket) fun m =>
        Rests g i stop (run m) ∧ Stay live own g run k m ∧ Keeps ((run k).wave g i).regs ((run m).wave g i).regs [c.addr, c.addr + 1, c.value] [c.t, c.flag] ∧
          (known → Lives live k m → ∀ other ∈ rest, Level over level ticket m other) := by
  have scalars := apart.scalars
  simp only [WarpRegs.scalar, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true] at scalars
  obtain ⟨⟨wt, wl, wf⟩, ⟨tl, tf⟩, lf⟩ := scalars
  have below : ∀ index ∈ [c.t, c.flag], index < execReg := fun index member => apart.below index (by simp [WarpRegs.scalar] at member ⊢; tauto)
  intro rest
  induction rest with
  | nil =>
    rintro - known k pc stop - rfl rests - - -
    have done : Rests g i pc (run k) ∧ Stay live own g run k k ∧ Keeps ((run k).wave g i).regs ((run k).wave g i).regs [c.addr, c.addr + 1, c.value] [c.t, c.flag] ∧
        (known → Lives live k k → ∀ other ∈ ([] : List Nat), Level over level ticket k other) := ⟨rests, .self _, (Keeps.refl _).mono (by simp) (by simp), by simp⟩
    exact ⟨fun m later => .inl ⟨k, le_rfl, later, done⟩, fun _ _ => ⟨k, le_rfl, done⟩⟩
  | cons other rest ih =>
    intro small known k pc stop alone placed rests ready want near
    obtain ⟨_, ⟨branch, offset, size, body, fetch, back, rfl⟩, later⟩ := placed
    have inside := small other (by simp)
    have last := waits_rise _ _ _ later
    obtain ⟨p, see, compare⟩ := body.split
    have high := see.rises
    have high' := compare.rises
    let state (j : Nat) : Prop := Rests g i pc (run j) ∧ Stay live own g run k j ∧
      Keeps ((run k).wave g i).regs ((run j).wave g i).regs [c.addr, c.addr + 1, c.value] [c.t, c.flag]
    let late (j : Nat) : Prop := known ∧ ∀ j', j ≤ j' → live j' ∧ AllAt warps (over j') (level j') ticket
    refine Course.append (between := fun m => Rests g i (branch + size) (run m) ∧ Stay live own g run k m ∧
      Keeps ((run k).wave g i).regs ((run m).wave g i).regs [c.addr, c.addr + 1, c.value] [c.t, c.flag] ∧
      (known → Lives live k m → Level over level ticket m other))
      ((Course.loop (late := late) (state := state) (fun j after there => ?_) ⟨rests, .self _, (Keeps.refl _).mono (by simp) (by simp)⟩).weaken
        (fun _ _ there => there) (fun _ _ kept => kept) fun ⟨is, reached, all⟩ => ⟨reached, fun j from_ => ⟨is, fun j' later' => all j' (from_.trans later')⟩⟩)
      last fun k₁ after₁ there => ?_
    · obtain ⟨rests₂, kept₂, keeps₂⟩ := there
      have ready₂ := ready.keep apart.words keeps₂ (by clear * -; intro x; simp [WordRegs.vector]) below
      refine Course.append ((sees (known := known) (mine := ticket) apart inside bound (fun _ => levels) levels.clean see steps (alone.later after) rests₂ ready₂
        (fun is => by rw [keeps₂.2 _ (by simp [wt, wf])]; exact want is) fun is j' from_ => near is j' (after.trans from_)).weaken (fun _ _ there => there)
          fun _ _ kept => kept₂.trans kept) (by omega) fun k₃ after₃ there => ?_
      obtain ⟨rests₃, kept₃, keeps₃, s, from_, before, -, sign⟩ := there
      obtain ⟨r, run₄, flag, keeps₄⟩ := scalar_compare .ltI32 (.reg c.t) (.lit 0) ((run k₃).wave g i).regs
      refine Course.append ((Course.line run₄ steps (alone.later (by omega)) compare rests₃ rfl).weaken (fun _ _ there => there)
        fun _ _ kept => (kept₂.trans kept₃).trans kept) (by omega) fun k₄ after₄ there => ?_
      obtain ⟨rests₄, regs₄, kept₄⟩ := there
      have kept₄ := (kept₂.trans kept₃).trans kept₄
      refine (Course.branch steps (alone.later (by omega)) fetch rests₄).weaken (fun m after₅ there => ?_) fun _ _ kept => kept₄.trans kept
      obtain ⟨later', rests₅, regs₅, kept₅⟩ := there
      have kept₅ := kept₄.trans kept₅
      rw [← regs₄] at flag keeps₄
      have all := ((keeps₂.append keeps₃).append keeps₄).mono (v' := [c.addr, c.addr + 1, c.value]) (s' := [c.t, c.flag]) (by clear * -; intro x; simp; tauto)
        (by clear * -; intro x; simp; tauto)
      rw [← regs₅] at all
      have flag' : known → live s → (((run k₄).wave g i).regs.scc = true ↔ ¬over s other ∧ level s other < ticket) := fun is here => by
        rw [flag]
        exact sign is here
      refine ⟨by omega, ?_⟩
      cases scc : ((run k₄).wave g i).regs.scc with
      | false =>
        rw [scc] at rests₅ flag'
        refine .inl ⟨rests₅, kept₅, all, fun is lives => levels.later inside (show s ≤ m by omega) ?_⟩
        by_contra not
        rw [Level, not_or, Nat.not_le] at not
        exact absurd ((flag' is (lives s (by omega) (by omega))).mpr not) (by decide)
      | true =>
        rw [scc] at rests₅ flag'
        refine .inr ⟨⟨by rw [← back]; exact rests₅, kept₅, all⟩, fun ⟨is, late'⟩ => ?_⟩
        obtain ⟨here, enough⟩ := late' s (by omega)
        have behind := (flag' is here).mp rfl
        have := (enough other inside).resolve_left behind.1
        omega
    · obtain ⟨rests₁, kept₁, keeps₁, over₁⟩ := there
      have ready₁ := ready.keep apart.words keeps₁ (by clear * -; intro x; simp [WordRegs.vector]) below
      refine (ih (fun found member => small found (by simp [member])) known k₁ _ stop (alone.later after₁) later rests₁ ready₁
        (fun is => by rw [keeps₁.2 _ (by simp [wt, wf])]; exact want is) fun is j from_ => near is j (after₁.trans from_)).weaken (fun m after₂ there => ?_)
          fun _ _ kept => kept₁.trans kept
      obtain ⟨rests₂, kept₂, keeps₂, all⟩ := there
      refine ⟨rests₂, kept₁.trans kept₂, (keeps₁.append keeps₂).mono (by clear * -; intro x; simp; tauto) (by clear * -; intro x; simp; tauto), fun is lives found member => ?_⟩
      rcases List.mem_cons.mp member with rfl | old
      · exact levels.later inside after₂ (over₁ is (lives.part le_rfl after₂))
      · exact all is (lives.part after₁ le_rfl) found old

theorem wait_code_expected : WaitCodeExpected Group waves := by
  intro program g i run c over level warps ticket from' pc stop lane apart positive bound placed steps levels rests ready want close past
  have course := Course.strip (during := fun _ => True) (goal := past) (ends := ∃ reached, ∀ n, reached ≤ n → AllAt warps (over n) (level n) ticket) positive
    ((waits (live := NotYet g i run from' stop) (own := fun _ _ => False) apart bound levels steps (List.range warps) (fun _ => List.mem_range.mp) True from' pc stop
      (fun _ _ _ _ _ _ never => never.elim) placed rests ready (fun _ => want) fun _ j after live => (close j after live).nearby le_rfl (Nat.le_succ _)).weaken
        (fun m after there => ⟨there.1, fun lives => ⟨after, there.1, fun other inside => there.2.2.2 trivial lives other (List.mem_range.mpr inside),
          there.2.2.1.mono (List.Subset.refl _) (by clear * -; intro x; simp [WarpRegs.scalar]; tauto)⟩⟩) (fun _ _ _ _ => trivial)
            fun ⟨never, reached, all⟩ => ⟨trivial, max reached from', fun j after => ⟨never j (by omega), all j (by omega)⟩⟩)
  refine ⟨fun n after => (course.safe n after).imp (fun ⟨b, _, before, there⟩ => ⟨b, before, there.2⟩) fun inside => inside.1.1, fun fair ends => ?_⟩
  obtain ⟨b, -, there⟩ := course.fair fair ends
  exact ⟨b, there.2⟩

theorem arriveLevel_bounds (warps : Nat) (over : Nat → Prop) (level : Nat → Nat) (warp : Nat) :
    level warp ≤ arriveLevel warps over level warp ∧ arriveLevel warps over level warp ≤ level warp + 1 := by
  unfold arriveLevel
  split_ifs <;> omega

theorem numbered_barrier_expected : NumberedBarrierExpected Group waves := by
  intro program g i run c over level warps warp from' pc top stop lane apart positive inside bound placed waits' steps levels rests ready here rules past
  have alone : Alone (NotYet g i run from' stop) (Mine c warp) g i run from' := fun j after same live => (rules j after live).2 same
  have close : ∀ j, from' ≤ j → NotYet g i run from' stop j → CloseTo warps (over j) (level j) (level from' warp) := fun j after live => (rules j after live).1
  have below : ∀ index ∈ c.scalar, index < execReg := apart.below
  -- The ticket is the number after the arrival. It is known once the warp is past it.
  have course : Course program g i run from' stop (fun _ => True) ((∀ q, from' ≤ q → NotYet g i run from' stop q) ∧
      ∃ reached, ∀ n, reached ≤ n → AllAt warps (over n) (level n) (level n warp)) fun m => Rests g i stop (run m) ∧ (Lives (NotYet g i run from' stop) from' m → past m) := by
    refine Course.append (arrives_course apart inside bound levels placed steps alone rests ready here fun j after live => (close j after live).nearby le_rfl (Nat.le_succ _))
      (waits_rise _ _ _ waits') fun k₁ after₁ there => ?_
    obtain ⟨rests₁, keeps₁, arrived⟩ := there
    by_cases lives₁ : Lives (NotYet g i run from' stop) from' k₁
    · obtain ⟨want, t, low, high, old, arrives, same⟩ := arrived lives₁
      have bounds := arriveLevel_bounds warps (over t) (level t) warp
      rw [← arrives.level, old, ← same] at bounds
      have ready₁ := ready.keep apart.words keeps₁ (by clear * -; intro x; simp [WordRegs.vector]) below
      refine (waits (ticket := level k₁ warp) apart bound levels steps (List.range warps) (fun _ => List.mem_range.mp) True k₁ top stop (alone.later after₁) waits'
        rests₁ ready₁ (fun _ => want) fun _ j after live => (close j (after₁.trans after) live).nearby bounds.1 bounds.2).weaken (fun m after₂ there => ?_)
          (fun _ _ _ => trivial) fun ⟨never, reached, all⟩ => ⟨trivial, max reached k₁, fun j after => ⟨never j (by omega), ?_⟩⟩
      · obtain ⟨rests₂, -, keeps₂, over₂⟩ := there
        refine ⟨rests₂, fun lives => ⟨rests₂, (keeps₁.append keeps₂).mono (by clear * -; intro x; simp; tauto) (by clear * -; intro x; simp [WarpRegs.scalar]; tauto),
          t, low, by omega, old, arrives, fun other small => ?_⟩⟩
        rw [← same]
        exact over₂ trivial (lives.part after₁ le_rfl) other (List.mem_range.mpr small)
      · have here := all j (by omega)
        exact fun other small => (here other small).imp_right (levels.up inside (show k₁ ≤ j by omega)).trans
    · exact ((waits (ticket := 0) apart bound levels steps (List.range warps) (fun _ => List.mem_range.mp) False k₁ top stop (alone.later after₁) waits'
        rests₁ (ready.keep apart.words keeps₁ (by clear * -; intro x; simp [WordRegs.vector]) below) False.elim False.elim).weaken (fun m after₂ there => ⟨there.1, fun lives => absurd (lives.part le_rfl after₂) lives₁⟩)
          (fun _ _ _ => trivial) fun ⟨never, _⟩ => absurd (fun q low _ => never q low) lives₁)
  have course := Course.strip (during := fun _ => True) positive (course.weaken (fun _ _ there => there) (fun _ _ _ _ => trivial))
  refine ⟨fun n after => (course.safe n after).imp (fun ⟨b, _, before, there⟩ => ⟨b, before, there.2⟩) fun inside => inside.1.1, fun fair ends => ?_⟩
  obtain ⟨b, -, there⟩ := course.fair fair ends
  exact ⟨b, there.2⟩

end AMDGPU.Lowering.Rows
