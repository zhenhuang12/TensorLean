import AMDGPU.Lowering.Instr.ClusterSync
import AMDGPU.Reconstruct.NumberedCode
import AMDGPU.Reconstruct.NumberedRunSpec

/-! Proof that a run that uses the code of a barrier without a thread count is an execution of the barrier of PTX. First, each word changes only as
the code of its warp changes it, so the words count (`NumberedRun.levels`). Then the numbers stand for a barrier at each step
(`NumberedRun.stands`), so they are close, which the code needs to compare them. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {live : Nat → Prop} {run : Nat → Machine Group waves} {lane : Fin 64} {ends known : Prop} {c : WarpRegs}
  {over : Nat → Nat → Prop} {level : Nat → Nat → Nat} {base warps warp : Nat} {site : Nat → Fin waves}

/-! ### One change in a piece of code -/

/-- From step `k` to step `m` the word of the warp changes at most in step `t`, of which `fact` holds. -/
def Once (live : Nat → Prop) (c : WarpRegs) (warp : Nat) (g : Group) (run : Nat → Machine Group waves) (fact : Nat → Prop) (k m t : Nat) : Prop :=
  k ≤ t ∧ t < m ∧ Stay live (Mine c warp) g run k t ∧ Stay live (Mine c warp) g run (t + 1) m ∧ fact t

/-- If the word changes in step `n` before the end of the code, then `n` is that step. -/
theorem change_at {fact : Nat → Prop} {k stop n : Nat}
    (course : Course program g i run k stop (fun m => Stay (· ≤ n) (Mine c warp) g run k m ∨ ∃ t, Once (· ≤ n) c warp g run fact k m t) ends
      fun m => Rests g i stop (run m) ∧ ∃ t, Once (· ≤ n) c warp g run fact k m t)
    (after : k ≤ n) (inside : NotYet g i run k stop n) (changed : c.word (run (n + 1)) g warp ≠ c.word (run n) g warp) :
    Stay (· ≤ n) (Mine c warp) g run k n ∧ fact n := by
  have same {a : Nat} (low : a ≤ n) (stay : Stay (· ≤ n) (Mine c warp) g run a (n + 1)) : False := by
    have word := stay_word stay fun q _ high => Nat.lt_succ_iff.mp high
    exact changed ((word (n + 1) (by omega) le_rfl).trans (word n low (by omega)).symm)
  have once : ∀ t, Once (· ≤ n) c warp g run fact k (n + 1) t → Stay (· ≤ n) (Mine c warp) g run k n ∧ fact n := by
    rintro t ⟨low, high, first, last, holds⟩
    rcases Nat.lt_or_ge t n with early | late
    · exact (same early last).elim
    · cases (by omega : t = n)
      exact ⟨first, holds⟩
  rcases course.safe (n + 1) (by omega) with ⟨b, low, high, rests, t, done⟩ | ⟨-, stay | ⟨t, done⟩⟩
  · rcases Nat.lt_or_ge n b with last | early
    · cases (by omega : b = n + 1)
      exact once t done
    · exact (inside b (by have := done.1; have := done.2.1; omega) early rests).elim
  · exact (same after stay).elim
  · exact once t done

/-- What the arrival adds to the word. It is 2 only if no warp was behind. -/
def Adds (known : Prop) (live : Nat → Prop) (c : WarpRegs) (warps warp : Nat) (g : Group) (run : Nat → Machine Group waves) (over : Nat → Nat → Prop)
    (level : Nat → Nat → Nat) (k t : Nat) : Prop :=
  ∃ more : Word, WordStep g c.space (c.place warp) (((run t).memory g c.space).read (c.place warp) + more) (run t) (run (t + 1)) ∧
    (more = 0 ∨ more = 2 ∧ (known → Lives live k t → ∀ other < warps, Level over level (level k warp) t other))

theorem arrive_parts {pc stop k : Nat} (apart : c.Apart) (inside : warp < warps) (bound : c.place warps ≤ c.room)
    (levels : known → Levels c run g warps over level)
    (clean : ∀ warp < warps, Clean run 0 c.space (c.place warp)) (placed : PlacedAt program pc (c.arrive warps warp) stop)
    (steps : Machine.Trace program run) (alone : Alone live (Mine c warp) g i run k)
    (rests : Rests g i pc (run k)) (ready : c.toWordRegs.Ready ((run k).wave g i).regs lane) (here : known → ¬over k warp)
    (near : known → ∀ j, k ≤ j → live j → Nearby warps (over j) (level j) (level k warp)) :
    Course program g i run k stop
      (fun m => Stay live (Mine c warp) g run k m ∨ ∃ t, Once live c warp g run (Adds known live c warps warp g run over level k) k m t) ends
      fun m => Rests g i stop (run m) ∧ c.Kept ((run k).wave g i).regs ((run m).wave g i).regs ∧
        ∃ t, Once live c warp g run (Adds known live c warps warp g run over level k) k m t := by
  have fits : WordRegs.Fits c.space (c.place warp) := place_fits c inside bound
  have belowW : ∀ index ∈ [c.want, c.low], index < execReg := fun index member => apart.below index (by simp [WarpRegs.scalar] at member ⊢; tauto)
  have belowS : ∀ index ∈ [c.t, c.low, c.flag], index < execReg := fun index member => apart.below index (by simp [WarpRegs.scalar] at member ⊢; tauto)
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
  refine Course.append ((begins (ends := ends) apart inside fits levels clean (load.join take) steps alone rests ready here).weaken (fun _ _ there => there)
    fun _ _ kept => .inl kept) (h₂.trans h₃) fun k₂ after₂ there => ?_
  obtain ⟨rests₂, kept₂, keeps₁, blank, want₂⟩ := there
  have ready₂ := ready.keep apart.words keeps₁ (List.Subset.refl _) belowW
  refine Course.append ((scans (ends := ends) (known := known ∧ Lives live k k₂) (mine := level k warp) apart bound (fun is => levels is.1) clean steps
    (alone.later after₂) rests₂ ready₂ (fun is => want₂ is.1 is.2) blank (fun is _ from_ => near is.1 _ (after₂.trans from_)) warps le_rfl p₃ scan).weaken
      (fun _ _ there => there) fun _ _ kept => .inl (kept₂.trans kept)) h₃ fun k₃ after₃ there => ?_
  obtain ⟨rests₃, kept₃, keeps₄, found⟩ := there
  have kept₃ := kept₂.trans kept₃
  have ready₃ := ready₂.keep apart.words keeps₄ sub.2 belowS
  have full : ∀ m t, (k₃ ≤ t ∧ t < m ∧ Stay live (Mine c warp) g run k₃ t ∧ Stay live (Mine c warp) g run (t + 1) m ∧
      WordStep g c.space (c.place warp) (((run t).memory g c.space).read (c.place warp) +
        if (((run k₃).wave g i).regs.sgpr c.low).slt 0#32 then 0#32 else 2#32) (run t) (run (t + 1))) →
      Once live c warp g run (Adds known live c warps warp g run over level k) k m t := by
    rintro m t ⟨from₅, before₅, first₅, last₅, step⟩
    refine ⟨by omega, before₅, kept₃.trans first₅, last₅, _, step, ?_⟩
    cases negative : (((run k₃).wave g i).regs.sgpr c.low).slt 0#32 with
    | true => exact .inl rfl
    | false =>
      refine .inr ⟨rfl, fun is lives other small => ?_⟩
      rcases found ⟨is, lives.part le_rfl (by omega)⟩ (lives.part after₂ from₅) with ⟨contra, -⟩ | ⟨-, all⟩
      · rw [negative] at contra
        cases contra
      · exact (levels is).later small from₅ (all other small)
  refine (counts (ends := ends) apart fits placed steps (alone.later (after₂.trans after₃)) rests₃ ready₃
    ((clean warp inside).later (Nat.zero_le _))).weaken (fun m after₅ there => ?_)
    fun m _ there => there.elim (fun kept => .inl (kept₃.trans kept)) fun ⟨t, done⟩ => .inr ⟨t, full m t done⟩
  obtain ⟨rests₅, keeps₉, -, t, done⟩ := there
  exact ⟨rests₅, ((keeps₁.append keeps₄).append keeps₉).mono vregs sregs, t, full m t done⟩

theorem leave_parts {pc stop k : Nat} (apart : c.Apart) (inside : warp < warps) (bound : c.place warps ≤ c.room)
    (clean : Clean run 0 c.space (c.place warp))
    (placed : PlacedAt program pc (c.leave warp) stop) (steps : Machine.Trace program run)
    (alone : Alone live (Mine c warp) g i run k) (rests : Rests g i pc (run k)) (ready : c.toWordRegs.Ready ((run k).wave g i).regs lane) :
    let fact (t : Nat) : Prop := WordStep g c.space (c.place warp) (((run t).memory g c.space).read (c.place warp) ||| 1#32) (run t) (run (t + 1))
    Course program g i run k stop (fun m => Stay live (Mine c warp) g run k m ∨ ∃ t, Once live c warp g run fact k m t) ends
      fun m => Rests g i stop (run m) ∧ ∃ t, Once live c warp g run fact k m t := by
  intro fact
  have value_ := apart.words.value
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at value_
  obtain ⟨middle, line, act⟩ := placed.split
  obtain ⟨r, run₁, data, keeps⟩ := mov_literal c.value 1 ((run k).wave g i).regs
  have data := Single.writes ⟨ready.one⟩ data
  refine Course.append ((Course.line run₁ steps alone line rests rfl).weaken (fun _ _ there => there) fun _ _ kept => .inl kept) act.rises
    fun k₁ after₁ there => ?_
  obtain ⟨rests₁, regs₁, kept₁⟩ := there
  rw [← regs₁] at data keeps
  have ready₁ := ready.keep apart.words keeps (by simp [WordRegs.vector]) (by simp)
  refine (WordRegs.acts (space := c.space) (op := .or) (dst := none) (data := c.value) apart.words (place_fits c inside bound) act steps
    (alone.later after₁) rests₁ ready₁ data (by simpa using value_.2) (by decide)
    (clean.later (Nat.zero_le _))).weaken (fun m _ there => ?_) fun m _ there =>
      there.elim (fun kept => .inl (kept₁.trans kept)) fun ⟨t, from₂, before₂, first₂, last₂, step⟩ => .inr ⟨t, by omega, before₂, kept₁.trans first₂, last₂, step⟩
  obtain ⟨rests₂, -, t, ⟨from₂, before₂, first₂, last₂, step⟩, -⟩ := there
  exact ⟨rests₂, t, by omega, before₂, kept₁.trans first₂, last₂, step⟩

/-! ### Which operations reach the words -/

theorem WarpRegs.At.word (at_ : c.At base) (n warp : Nat) : c.word (run n) g warp = barWord run g base n warp := by
  unfold WarpRegs.word WarpRegs.place barWord
  rw [at_.base, at_.space]
  rfl

theorem WarpRegs.At.bound (at_ : c.At base) (bound : base + 4 * warps ≤ 2 ^ 32) : c.place warps ≤ c.room := by
  unfold WarpRegs.place WarpRegs.room
  rw [at_.base, at_.space]
  exact bound

/-- Every workgroup finds the last value of a word in LDS. -/
theorem WarpRegs.At.clean (at_ : c.At base) (place : Nat) : Clean run 0 c.space place := fun global => by
  rw [at_.space] at global
  cases global

theorem SameWord.word {n : Nat} (same : SameWord run g base n warp) : barWord run g base (n + 1) warp = barWord run g base n warp := by
  unfold barWord Memory.read
  rw [same _ (by omega) (by omega), same _ (by omega) (by omega), same _ (by omega) (by omega), same _ le_rfl (by omega)]

theorem BarrierWords.kept (R : BarrierWords program run g base warps site) (small : warp < warps) {n : Nat}
    (same : (run (n + 1)).wave g (site warp) = (run n).wave g (site warp)) : SameWord run g base n warp := by
  rcases R.own n with all | ⟨other, _, -, others, changes⟩
  · exact all warp small
  · exact others warp small fun equal => changes (equal ▸ same)

theorem BarrierWords.alone (R : BarrierWords program run g base warps site) (small : warp < warps) (at_ : c.At base) (k : Nat) :
    Alone live (Mine c warp) g (site warp) run k := by
  rintro j - same - space byte ⟨equal, low, high⟩
  have place : c.place warp = base + 4 * warp := by rw [WarpRegs.place, at_.base]
  rw [place] at low high
  rw [equal, at_.space]
  exact ⟨R.kept small same byte low high, nofun⟩

/-! ### What the words count -/

/-- The word says that the warp has ended. -/
def barOver (run : Nat → Machine Group waves) (g : Group) (base k warp : Nat) : Prop := barWord run g base k warp % 2 = 1

/-- How often 2 was added to the word. -/
def barLevel (run : Nat → Machine Group waves) (g : Group) (base : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, warp => barLevel run g base k warp + if barWord run g base (k + 1) warp = (barWord run g base k warp + 2) % 2 ^ 32 then 1 else 0

theorem barWord_lt (n warp : Nat) : barWord run g base n warp < 2 ^ 32 := BitVec.isLt _

theorem InCode.start {code : WarpRegs → List Instr} {from' n : Nat} (visit : InCode program run g i base code from' n) :
    InCode program run g i base code from' from' := by
  obtain ⟨c, pc, stop, lane, at_, placed, rests, ready, -, -⟩ := visit
  exact ⟨c, pc, stop, lane, at_, placed, rests, ready, le_rfl, fun b low high => by omega⟩

/-- A change in the code of the arrival. -/
theorem BarrierWords.arrival (R : BarrierWords program run g base warps site) (small : warp < warps) {from' n : Nat}
    (visit : InCode program run g (site warp) base (·.arrive warps warp) from' n)
    (changed : barWord run g base (n + 1) warp ≠ barWord run g base n warp)
    (levels : known → ∀ c : WarpRegs, c.At base → Levels c run g warps (barOver run g base) (barLevel run g base))
    (even : known → barWord run g base from' warp % 2 = 0)
    (near : known → ∀ j, from' ≤ j → j ≤ n → Nearby warps (barOver run g base j) (barLevel run g base j) (barLevel run g base from' warp)) :
    (∀ j, from' ≤ j → j ≤ n → barWord run g base j warp = barWord run g base from' warp) ∧
      barWord run g base (n + 1) warp = (barWord run g base n warp + 2) % 2 ^ 32 ∧
      (known → ∀ other < warps, Level (barOver run g base) (barLevel run g base) (barLevel run g base from' warp) n other) := by
  obtain ⟨c, pc, stop, lane, at_, placed, rests, ready, after, inside⟩ := visit
  have course := (arrive_parts (known := known) (live := (· ≤ n)) (ends := True) at_.apart small (at_.bound R.bound) (fun is => levels is c at_) (fun _ _ => at_.clean _) placed R.steps
    (R.alone small at_ from') rests ready (fun is => by have := even is; unfold barOver; omega) near).weaken
      (goal' := fun m => Rests g (site warp) stop (run m) ∧ ∃ t, Once (· ≤ n) c warp g run
        (Adds known (· ≤ n) c warps warp g run (barOver run g base) (barLevel run g base) from') from' m t)
      (fun _ _ there => ⟨there.1, there.2.2⟩) fun _ _ there => there
  obtain ⟨stay, more, step, added⟩ := change_at course after inside (by rw [at_.word, at_.word]; exact changed)
  have words := stay_word stay fun q _ high => high.le
  have next : barWord run g base (n + 1) warp = (barWord run g base n warp + more.toNat) % 2 ^ 32 := by
    rw [← at_.word, ← at_.word]
    exact (congrArg BitVec.toNat step.place.1).trans (BitVec.toNat_add ..)
  refine ⟨fun j low high => by rw [← at_.word, ← at_.word]; exact words j low high, ?_⟩
  rcases added with rfl | ⟨rfl, all⟩
  · refine (changed (next.trans ?_)).elim
    rw [show (0 : Word).toNat = 0 from rfl, Nat.add_zero, Nat.mod_eq_of_lt (barWord_lt n warp)]
  · exact ⟨next, fun is => all is fun q _ high => high.le⟩

/-- A change in the code of the end. -/
theorem BarrierWords.departure (R : BarrierWords program run g base warps site) (small : warp < warps) {from' n : Nat}
    (visit : InCode program run g (site warp) base (·.leave warp) from' n)
    (changed : barWord run g base (n + 1) warp ≠ barWord run g base n warp) :
    barWord run g base n warp % 2 = 0 ∧ barWord run g base (n + 1) warp = barWord run g base n warp + 1 := by
  obtain ⟨c, pc, stop, lane, at_, placed, rests, ready, after, inside⟩ := visit
  obtain ⟨-, step⟩ := change_at (leave_parts (live := (· ≤ n)) (ends := True) at_.apart small (at_.bound R.bound) (at_.clean _) placed R.steps
    (R.alone small at_ from') rests ready) after inside (by rw [at_.word, at_.word]; exact changed)
  have next : barWord run g base (n + 1) warp = (((run n).memory g c.space).read (c.place warp) ||| 1#32).toNat := by
    rw [← at_.word]
    exact congrArg BitVec.toNat step.place.1
  have word : (((run n).memory g c.space).read (c.place warp)).toNat = barWord run g base n warp := (at_.word n warp)
  have now : barWord run g base n warp % 2 = 0 := by
    by_contra odd
    refine changed (next.trans ((congrArg BitVec.toNat (BitVec.eq_of_getLsbD_eq fun index _ => ?_)).trans word))
    rw [BitVec.getLsbD_or]
    cases index with
    | zero =>
      rw [BitVec.getLsbD, word, Nat.testBit_zero, decide_eq_true (by omega : barWord run g base n warp % 2 = 1)]
      rfl
    | succ index => simp
  refine ⟨now, ?_⟩
  have bits : ((run n).memory g c.space).read (c.place warp) &&& 1#32 = 0#32 := BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_and, word, show (1#32).toNat = 1 from rfl, Nat.and_one_is_mod, now]
    rfl)
  rw [next, ← BitVec.add_eq_or_of_and_eq_zero _ _ bits, BitVec.toNat_add, word]
  have := barWord_lt (run := run) (g := g) (base := base) n warp
  change (_ + 1) % 2 ^ 32 = _
  omega

/-- How the words change in a step. -/
theorem BarrierWords.change (R : BarrierWords program run g base warps site) (n : Nat) :
    (∀ warp < warps, barWord run g base (n + 1) warp = barWord run g base n warp) ∨
      ∃ warp < warps, barWord run g base (n + 1) warp ≠ barWord run g base n warp ∧
        (∀ other < warps, other ≠ warp → barWord run g base (n + 1) other = barWord run g base n other) ∧ ∃ from',
        (InCode program run g (site warp) base (·.arrive warps warp) from' n ∧
          (∀ j, from' ≤ j → j ≤ n → barWord run g base j warp = barWord run g base from' warp) ∧
          barWord run g base (n + 1) warp = (barWord run g base n warp + 2) % 2 ^ 32) ∨
        (InCode program run g (site warp) base (·.leave warp) from' n ∧ barWord run g base n warp % 2 = 0 ∧
          barWord run g base (n + 1) warp = barWord run g base n warp + 1) := by
  rcases R.own n with all | ⟨warp, small, ⟨from', visit⟩, others, -⟩
  · exact .inl fun warp small => (all warp small).word
  by_cases same : barWord run g base (n + 1) warp = barWord run g base n warp
  · refine .inl fun other inside => ?_
    by_cases equal : other = warp
    · exact equal ▸ same
    · exact (others other inside equal).word
  refine .inr ⟨warp, small, same, fun other inside equal => (others other inside equal).word, from', ?_⟩
  exact visit.imp (fun visit => ⟨visit, (R.arrival (known := False) small visit same False.elim False.elim False.elim).1,
    (R.arrival (known := False) small visit same False.elim False.elim False.elim).2.1⟩) fun visit => ⟨visit, R.departure small visit same⟩

theorem NumberedRun.change (R : NumberedRun program run g base warps site) (n : Nat) :
    (∀ warp < warps, barWord run g base (n + 1) warp = barWord run g base n warp) ∨
      ∃ warp < warps, barWord run g base n warp % 2 = 0 ∧
        (∀ other < warps, other ≠ warp → barWord run g base (n + 1) other = barWord run g base n other) ∧ ∃ from',
        (InCode program run g (site warp) base (·.arrive warps warp) from' n ∧
          barWord run g base (n + 1) warp = (barWord run g base n warp + 2) % 2 ^ 32) ∨
        (InCode program run g (site warp) base (·.leave warp) from' n ∧ barWord run g base (n + 1) warp = barWord run g base n warp + 1) := by
  rcases R.toBarrierWords.change n with all | ⟨warp, small, -, others, from', ⟨visit, still, word⟩ | ⟨visit, even, word⟩⟩
  · exact .inl all
  · refine .inr ⟨warp, small, ?_, others, from', .inl ⟨visit, word⟩⟩
    rw [still n (by obtain ⟨_, _, _, _, _, _, _, _, after, _⟩ := visit; exact after) le_rfl]
    exact R.last from' warp small (.inl visit.start)
  · exact .inr ⟨warp, small, even, others, from', .inr ⟨visit, word⟩⟩

theorem NumberedRun.levels (R : NumberedRun program run g base warps site) (c : WarpRegs) (at_ : c.At base) :
    Levels c run g warps (barOver run g base) (barLevel run g base) := by
  have next : ∀ k, ∀ warp < warps, (barWord run g base (k + 1) warp = barWord run g base k warp ∧ barLevel run g base (k + 1) warp = barLevel run g base k warp) ∨
      (barWord run g base k warp % 2 = 0 ∧ barWord run g base (k + 1) warp = (barWord run g base k warp + 2) % 2 ^ 32 ∧
        barLevel run g base (k + 1) warp = barLevel run g base k warp + 1) ∨
      (barWord run g base k warp % 2 = 0 ∧ barWord run g base (k + 1) warp = barWord run g base k warp + 1 ∧
        barLevel run g base (k + 1) warp = barLevel run g base k warp) := by
    intro k warp small
    have size := barWord_lt (run := run) (g := g) (base := base) k warp
    have stays (same : barWord run g base (k + 1) warp = barWord run g base k warp) : barLevel run g base (k + 1) warp = barLevel run g base k warp := by
      rw [barLevel, ite_eq_right (by rw [same]; omega), Nat.add_zero]
    rcases R.change k with all | ⟨other, inside, even, others, _, ⟨-, word⟩ | ⟨-, word⟩⟩
    · exact .inl ⟨all warp small, stays (all warp small)⟩
    all_goals
      by_cases equal : warp = other
      swap
      · exact .inl ⟨others warp small equal, stays (others warp small equal)⟩
      subst equal
    · exact .inr (.inl ⟨even, word, by rw [barLevel, ite_eq_left word]⟩)
    · exact .inr (.inr ⟨even, word, by rw [barLevel, ite_eq_right (by rw [word]; omega), Nat.add_zero]⟩)
  have value : ∀ k, ∀ warp < warps, barWord run g base k warp = (2 * barLevel run g base k warp + barWord run g base k warp % 2) % 2 ^ 32 := by
    intro k warp small
    induction k with
    | zero => rw [R.start warp small]; rfl
    | succ k before => rcases next k warp small with there | there | there <;> omega
  refine ⟨fun k warp small here => ?_, fun k warp small here => ?_, fun k warp small => ?_, fun k warp small here => ?_,
    fun _ _ => at_.clean _⟩
  · have := value k warp small
    rw [at_.word]
    unfold barOver at here
    omega
  · have := value k warp small
    rw [at_.word]
    unfold barOver at here
    omega
  · rcases next k warp small with there | there | there <;> omega
  · unfold barOver at here ⊢
    rcases next k warp small with there | there | there <;> omega

/-! ### The barrier of PTX -/

theorem barLevel_same {n warp : Nat} (same : barWord run g base (n + 1) warp = barWord run g base n warp) :
    barLevel run g base (n + 1) warp = barLevel run g base n warp := by
  have := barWord_lt (run := run) (g := g) (base := base) n warp
  rw [barLevel, ite_eq_right (by rw [same]; omega), Nat.add_zero]

theorem LevelsStand.congr {round : WarpRound} {over over' : Nat → Prop} {level level' : Nat → Nat} (stands : LevelsStand warps round over level)
    (same : ∀ warp < warps, (over' warp ↔ over warp) ∧ level' warp = level warp) : LevelsStand warps round over' level' :=
  ⟨fun warp small alive => by
      have here := stands.live warp small alive
      exact ⟨fun gone => here.1 ((same warp small).1.mp gone), (same warp small).2.trans here.2⟩,
    fun warp small gone => (same warp small).1.mpr (stands.ended warp small gone), stands.opened⟩

theorem LevelsStand.alive {round : WarpRound} {over : Nat → Prop} {level : Nat → Nat} (stands : LevelsStand warps round over level)
    (small : warp < warps) (here : ¬over warp) : warp ∉ round.ended := fun gone => here (stands.ended warp small gone)

theorem LevelsStand.least {round : WarpRound} {over : Nat → Prop} {level : Nat → Nat} (stands : LevelsStand warps round over level)
    (small : warp < warps) : over warp ∨ round.number ≤ level warp := by
  by_cases gone : warp ∈ round.ended
  · exact .inl (stands.ended warp small gone)
  · right
    rw [(stands.live warp small gone).2]
    split_ifs <;> omega

/-- The numbers of two warps that are there differ by at most 1. -/
theorem LevelsStand.near {round : WarpRound} {over : Nat → Prop} {level : Nat → Nat} (stands : LevelsStand warps round over level)
    {a b : Nat} (small : a < warps) (small' : b < warps) (here : ¬over a) (here' : ¬over b) : level a ≤ level b + 1 := by
  rw [(stands.live a small (stands.alive small here)).2, (stands.live b small' (stands.alive small' here')).2]
  split_ifs <;> omega

/-- If no warp is behind `ticket`, and some warp is there, the round before it has ended. -/
theorem LevelsStand.ended_before {round : WarpRound} {over : Nat → Prop} {level : Nat → Nat} {ticket : Nat} (stands : LevelsStand warps round over level)
    (small : warp < warps) (here : ¬over warp) (all : AllAt warps over level ticket) : ticket ≤ round.number := by
  by_contra above
  have low : ∀ other < warps, other ∈ round.ended ∨ other ∈ round.arrived := fun other inside => by
    by_contra out
    rw [not_or] at out
    have own := stands.live other inside out.1
    rw [ite_eq_right out.2] at own
    have := (all other inside).resolve_left own.1
    omega
  exact stands.opened ⟨List.ne_nil_of_mem ((low warp small).resolve_left (stands.alive small here)), low⟩

/-- What a step does to the barrier. -/
def Turn (program : Program) (run : Nat → Machine Group waves) (g : Group) (base warps : Nat) (site : Nat → Fin waves) (n : Nat) (round round' : WarpRound) :
    Prop :=
  (round' = round ∧ ∀ warp < warps, barWord run g base (n + 1) warp = barWord run g base n warp) ∨
    ∃ warp < warps, warp ∉ round.ended ∧ barWord run g base (n + 1) warp ≠ barWord run g base n warp ∧ ∃ from',
      (InCode program run g (site warp) base (·.arrive warps warp) from' n ∧ round' = round.arrive warps warp) ∨
        (InCode program run g (site warp) base (·.leave warp) from' n ∧ barOver run g base (n + 1) warp ∧ round' = round.exit warps warp)

/-- The regs that stand for the words. -/
def someRegs (base : Nat) : WarpRegs :=
  { blank := 3, addr := 0, value := 2, t := 1, want := 0, low := 2, flag := 3, base }

theorem someRegs_at (base : Nat) : (someRegs base).At base := by
  refine ⟨⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩, rfl, rfl⟩ <;> simp [someRegs, WarpRegs.scalar, execReg]

theorem NumberedRun.turn (R : NumberedRun program run g base warps site) {n : Nat} {round : WarpRound}
    (before : ∀ j ≤ n, ∃ round, LevelsStand warps round (barOver run g base j) (barLevel run g base j))
    (stands : LevelsStand warps round (barOver run g base n) (barLevel run g base n)) :
    ∃ round', LevelsStand warps round' (barOver run g base (n + 1)) (barLevel run g base (n + 1)) ∧ Turn program run g base warps site n round round' := by
  have levels := R.levels _ (someRegs_at base)
  rcases R.change n with all | ⟨warp, small, even, others, from', visit⟩
  · exact ⟨round, stands.congr fun warp small => ⟨by unfold barOver; rw [all warp small], barLevel_same (all warp small)⟩, .inl ⟨rfl, all⟩⟩
  have here : ¬barOver run g base n warp := by unfold barOver; omega
  have alive := stands.alive small here
  have size := barWord_lt (run := run) (g := g) (base := base) n warp
  obtain ⟨arrive, exit, value, -⟩ := (barrier_levels_expected warps R.some).2 round _ _ stands warp small alive
  have same : ∀ other < warps, other ≠ warp → (barOver run g base (n + 1) other ↔ barOver run g base n other) ∧
      barLevel run g base (n + 1) other = barLevel run g base n other := fun other inside apart =>
    ⟨by unfold barOver; rw [others other inside apart], barLevel_same (others other inside apart)⟩
  rcases visit with ⟨visit, word⟩ | ⟨visit, word⟩
  · have changed : barWord run g base (n + 1) warp ≠ barWord run g base n warp := by omega
    have words := (R.arrival (known := False) small visit changed False.elim False.elim False.elim).1
    have after : from' ≤ n := by obtain ⟨_, _, _, _, _, _, _, _, after, _⟩ := visit; exact after
    have first : ¬barOver run g base from' warp := by
      have := R.last from' warp small (.inl visit.start)
      unfold barOver
      omega
    have still : ∀ j, from' ≤ j → j ≤ n → ¬barOver run g base j warp ∧ barLevel run g base j warp = barLevel run g base from' warp := fun j low high =>
      levels.still small first low fun j' low' high' => by
        rw [(someRegs_at base).word, (someRegs_at base).word]
        exact words j' low' (high'.trans high)
    have all := (R.arrival (known := True) small visit changed (fun _ => R.levels) (fun _ => R.last from' warp small (.inl visit.start)) fun _ j low high other inside there => by
      obtain ⟨round', stands'⟩ := before j high
      have own := still j low high
      have := stands'.near inside small there own.1
      have := stands'.near small inside own.1 there
      rw [own.2] at *
      omega).2.2 trivial
    have added : barLevel run g base (n + 1) warp = barLevel run g base n warp + 1 := by rw [barLevel, ite_eq_left word]
    refine ⟨_, arrive.congr fun other inside => ?_, .inr ⟨warp, small, alive, changed, from', .inl ⟨visit, rfl⟩⟩⟩
    by_cases equal : other = warp
    · subst equal
      refine ⟨⟨fun gone => ?_, fun gone => (here gone).elim⟩, ?_⟩
      · unfold barOver at gone here
        omega
      · rw [Function.update_self, added, arriveLevel, ite_eq_left]
        intro other' inside'
        rw [(still n after le_rfl).2]
        exact all other' inside'
    · rw [Function.update_of_ne equal]
      exact same other inside equal
  · have gone : barOver run g base (n + 1) warp := by unfold barOver; omega
    refine ⟨_, exit.congr fun other inside => ?_, .inr ⟨warp, small, alive, by omega, from', .inr ⟨visit, gone, rfl⟩⟩⟩
    by_cases equal : other = warp
    · subst equal
      exact ⟨⟨fun _ => .inr rfl, fun _ => gone⟩, by rw [barLevel, ite_eq_right (by rw [word]; omega), Nat.add_zero]⟩
    · exact ⟨⟨fun there => .inl ((same other inside equal).1.mp there), fun there => (same other inside equal).1.mpr (there.resolve_right equal)⟩,
        (same other inside equal).2⟩

/-- The barrier of PTX at each step. -/
theorem NumberedRun.stands (R : NumberedRun program run g base warps site) : ∃ rounds : Nat → WarpRound, rounds 0 = {} ∧
    ∀ n, LevelsStand warps (rounds n) (barOver run g base n) (barLevel run g base n) ∧ Turn program run g base warps site n (rounds n) (rounds (n + 1)) := by
  have first : LevelsStand warps {} (barOver run g base 0) (barLevel run g base 0) :=
    (barrier_levels_expected warps R.some).1.congr fun warp small => ⟨by unfold barOver; rw [R.start warp small]; simp, rfl⟩
  have all : ∀ n, ∀ j ≤ n, ∃ round, LevelsStand warps round (barOver run g base j) (barLevel run g base j) := by
    intro n
    induction n with
    | zero => exact fun j low => ⟨{}, by rw [Nat.le_zero.mp low]; exact first⟩
    | succ n before =>
      intro j low
      rcases Nat.lt_or_ge n j with last | early
      · obtain ⟨round, stands⟩ := before n le_rfl
        obtain ⟨round', stands', -⟩ := R.turn before stands
        exact ⟨round', by rw [show j = n + 1 by omega]; exact stands'⟩
      · exact before j early
  choose next stands turn using fun (n : Nat) (round : {round // LevelsStand warps round (barOver run g base n) (barLevel run g base n)}) =>
    R.turn (all n) round.2
  let chain : ∀ n, {round // LevelsStand warps round (barOver run g base n) (barLevel run g base n)} := fun n =>
    Nat.rec ⟨{}, first⟩ (fun n round => ⟨next n round, stands n round⟩) n
  exact ⟨fun n => (chain n).1, rfl, fun n => ⟨(chain n).2, turn n (chain n)⟩⟩

theorem settle_number (round : WarpRound) : round.number ≤ (round.settle warps).number := by
  unfold WarpRound.settle
  split_ifs
  · exact Nat.le_succ _
  · exact le_rfl

theorem Turn.rises {n : Nat} {round round' : WarpRound} (turn : Turn program run g base warps site n round round') : round.number ≤ round'.number := by
  rcases turn with ⟨rfl, -⟩ | ⟨warp, _, _, _, _, ⟨-, rfl⟩ | ⟨-, -, rfl⟩⟩
  · exact le_rfl
  · exact settle_number { round with arrived := round.arrived ++ [warp] }
  · exact settle_number { round with ended := round.ended ++ [warp] }

/-- The arrival that the code makes is one of the barrier. -/
theorem NumberedRun.arrives (R : NumberedRun program run g base warps site) {rounds : Nat → WarpRound} (small : warp < warps) (at_ : c.At base)
    (stands : ∀ n, LevelsStand warps (rounds n) (barOver run g base n) (barLevel run g base n) ∧
      Turn program run g base warps site n (rounds n) (rounds (n + 1))) {t : Nat}
    (arrives : WarpArrives c run g warps warp (barOver run g base) (barLevel run g base) t) :
    ArrivesIn warps rounds warp t ∧ barLevel run g base (t + 1) warp = (rounds t).number + 1 := by
  have alive := (stands t).1.alive small arrives.over.1
  obtain ⟨-, -, value, -⟩ := (barrier_levels_expected warps R.some).2 _ _ _ (stands t).1 warp small alive
  have level := arrives.level.trans value
  refine ⟨?_, level⟩
  rcases (stands t).2 with ⟨same, words⟩ | ⟨other, inside, _, changed, _, ⟨-, next⟩ | ⟨-, gone, next⟩⟩
  · refine .inr ⟨?_, same⟩
    have own := ((stands t).1.live warp small alive).2
    rw [← barLevel_same (words warp small), level] at own
    by_contra out
    rw [ite_eq_right out] at own
    omega
  all_goals
    have equal : other = warp := by
      by_contra apart
      refine changed (SameWord.word fun byte low high => ?_)
      have there := arrives.other byte (by rw [WarpRegs.place, at_.base]; omega)
      rwa [at_.space] at there
    subst equal
  · exact .inl next
  · exact (arrives.over.2 gone).elim

/-- From step `from'` to step `m` the number of the warp rises at most by 1, and the warp does not end. -/
def AtMostOne (run : Nat → Machine Group waves) (g : Group) (base warp from' m : Nat) : Prop :=
  ¬barOver run g base m warp ∧ barLevel run g base from' warp ≤ barLevel run g base m warp ∧ barLevel run g base m warp ≤ barLevel run g base from' warp + 1

theorem NumberedRun.arrival_bound (R : NumberedRun program run g base warps site) (small : warp < warps) (at_ : c.At base) {from' pc top : Nat}
    (placed : PlacedAt program pc (c.arrive warps warp) top) (rests : Rests g (site warp) pc (run from'))
    (ready : c.toWordRegs.Ready ((run from').wave g (site warp)).regs lane) :
    Course program g (site warp) run from' top (AtMostOne run g base warp from') False fun m => Rests g (site warp) top (run m) ∧
      from' < m ∧ AtMostOne run g base warp from' m ∧ c.Kept ((run from').wave g (site warp)).regs ((run m).wave g (site warp)).regs := by
  have levels := R.levels c at_
  have here : ¬barOver run g base from' warp := by
    have := R.last from' warp small (.inl ⟨c, pc, top, lane, at_, placed, rests, ready, le_rfl, fun b low high => by omega⟩)
    unfold barOver
    omega
  have stays {a b : Nat} (stay : Stay (fun _ => True) (Mine c warp) g run a b) (there : ¬barOver run g base a warp) :
      ¬barOver run g base b warp ∧ barLevel run g base b warp = barLevel run g base a warp :=
    levels.still small there stay.le (stay_word stay fun _ _ _ => trivial)
  have once : ∀ m t, Once (fun _ => True) c warp g run
      (Adds False (fun _ => True) c warps warp g run (barOver run g base) (barLevel run g base) from') from' m t → AtMostOne run g base warp from' m := by
    rintro m t ⟨-, -, first, last, more, step, added⟩
    have old := stays first here
    have word : c.word (run (t + 1)) g warp = (c.word (run t) g warp + more.toNat) % 2 ^ 32 :=
      (congrArg BitVec.toNat step.place.1).trans (BitVec.toNat_add ..)
    have next := levels.next small old.1
    have : ¬barOver run g base (t + 1) warp ∧ barLevel run g base t warp ≤ barLevel run g base (t + 1) warp ∧
        barLevel run g base (t + 1) warp ≤ barLevel run g base t warp + 1 := by
      rcases added with rfl | ⟨rfl, -⟩
      · have := next.1 (word.trans (by rw [show (0 : Word).toNat = 0 from rfl, Nat.add_zero]; exact Nat.mod_eq_of_lt (BitVec.isLt _)))
        exact ⟨this.1, by omega, by omega⟩
      · have := next.2.1 word
        exact ⟨this.1, by omega, by omega⟩
    have new := stays last this.1
    exact ⟨new.1, by omega, by omega⟩
  refine (arrive_parts (known := False) (live := fun _ => True) (ends := False) at_.apart small (at_.bound R.bound) False.elim (fun _ _ => at_.clean _) placed R.steps
    (R.alone small at_ from') rests ready False.elim False.elim).weaken (fun m _ there => ?_) fun m _ there => there.elim (fun stay => ?_)
      fun ⟨t, done⟩ => once m t done
  · obtain ⟨rests₁, keeps₁, t, done⟩ := there
    exact ⟨rests₁, by have := done.1; have := done.2.1; omega, once m t done, keeps₁⟩
  · have := stays stay here
    exact ⟨this.1, by omega, by omega⟩

/-- What holds inside holds as long as the wave has not been at the end. -/
theorem Course.inside {from' stop k : Nat} {during goal : Nat → Prop} {ends : Prop} (course : Course program g i run from' stop during ends goal)
    (at_end : ∀ m, goal m → Rests g i stop (run m) ∧ from' < m ∧ during m) (after : from' ≤ k) (lives : Lives (NotYet g i run from' stop) from' k) : during k := by
  rcases course.safe k after with ⟨b, -, high, there⟩ | ⟨-, bound⟩
  · obtain ⟨there, later, bound⟩ := at_end b there
    rcases Nat.lt_or_ge b k with early | late
    · exact (lives b later.le early b later le_rfl there).elim
    · cases (by omega : b = k)
      exact bound
  · exact bound

theorem NumberedRun.sync_bound (R : NumberedRun program run g base warps site) (small : warp < warps) (at_ : c.At base) {from' pc top stop : Nat}
    (placed : PlacedAt program pc (c.arrive warps warp) top) (waits' : c.Waits program (List.range warps) top stop)
    (rests : Rests g (site warp) pc (run from')) (ready : c.toWordRegs.Ready ((run from').wave g (site warp)).regs lane) :
    Course program g (site warp) run from' stop (AtMostOne run g base warp from') False fun m => Rests g (site warp) stop (run m) ∧
      from' < m ∧ AtMostOne run g base warp from' m := by
  have levels := R.levels c at_
  refine Course.append ((R.arrival_bound small at_ placed rests ready).weaken (fun _ _ there => there) fun _ _ there => there)
    (waits_rise _ _ _ waits') fun k₁ after₁ there => ?_
  obtain ⟨rests₁, later, bound₁, keeps₁⟩ := there
  have bounds : ∀ m, Stay (fun _ => True) (Mine c warp) g run k₁ m → AtMostOne run g base warp from' m := fun m stay => by
    have := levels.still small bound₁.1 stay.le (stay_word stay fun _ _ _ => trivial)
    have := bound₁.2
    exact ⟨by tauto, by omega, by omega⟩
  have ready₁ := ready.keep at_.apart.words keeps₁ (by clear * -; intro x; simp [WordRegs.vector]) at_.apart.below
  refine (waits (ticket := 0) at_.apart (at_.bound R.bound) levels R.steps (List.range warps) (fun _ => List.mem_range.mp) False k₁ top stop
    (R.alone small at_ k₁) waits' rests₁ ready₁ False.elim False.elim).weaken (fun m _ there => ⟨there.1, ?_, bounds m there.2.1⟩)
      (fun m _ stay => bounds m stay) False.elim
  have := there.2.1.le
  omega

/-- In the code the numbers of all warps are close to the one that the warp began with, and to the one that it has after its arrival. -/
theorem LevelsStand.nearby {round : WarpRound} {from' j ticket : Nat} (stands : LevelsStand warps round (barOver run g base j) (barLevel run g base j))
    (small : warp < warps) (own : AtMostOne run g base warp from' j) (low : barLevel run g base from' warp ≤ ticket)
    (high : ticket ≤ barLevel run g base from' warp + 1) : Nearby warps (barOver run g base j) (barLevel run g base j) ticket := fun other inside alive => by
  have := stands.near inside small alive own.1
  have := stands.near small inside own.1 alive
  have := own.2
  omega

/-! ### How a round ends -/

theorem settle_cases (round : WarpRound) : round.settle warps = round ∨ round.Done warps ∧ round.settle warps = { round with number := round.number + 1, arrived := [] } := by
  unfold WarpRound.settle
  split_ifs with done
  · exact .inr ⟨done, rfl⟩
  · exact .inl rfl

/-- How the barrier changes. -/
def BarrierMoves (program : Program) (run : Nat → Machine Group waves) (g : Group) (base warps : Nat) (site : Nat → Fin waves) (rounds : Nat → WarpRound) : Prop :=
  ∀ n, rounds (n + 1) = rounds n ∨ ∃ warp < warps, warp ∉ (rounds n).ended ∧ ∃ from',
    (InCode program run g (site warp) base (·.arrive warps warp) from' n ∧ rounds (n + 1) = (rounds n).arrive warps warp) ∨
      (InCode program run g (site warp) base (·.leave warp) from' n ∧ rounds (n + 1) = (rounds n).exit warps warp)

/-- In step `s` the warp arrives in the round `number`. -/
def Came (program : Program) (run : Nat → Machine Group waves) (g : Group) (base warps : Nat) (site : Nat → Fin waves) (rounds : Nat → WarpRound)
    (warp number s : Nat) : Prop := ∃ from', InCode program run g (site warp) base (·.arrive warps warp) from' s ∧ (rounds s).number = number ∧
  rounds (s + 1) = (rounds s).arrive warps warp

def Went (program : Program) (run : Nat → Machine Group waves) (g : Group) (base warps : Nat) (site : Nat → Fin waves) (rounds : Nat → WarpRound)
    (warp s : Nat) : Prop := ∃ from', InCode program run g (site warp) base (·.leave warp) from' s ∧ rounds (s + 1) = (rounds s).exit warps warp

theorem came_or_went {rounds : Nat → WarpRound} (first : rounds 0 = {}) (moves : BarrierMoves program run g base warps site rounds) (n : Nat) :
    (∀ warp ∈ (rounds n).arrived, ∃ s < n, Came program run g base warps site rounds warp (rounds n).number s) ∧
      ∀ warp ∈ (rounds n).ended, ∃ s < n, Went program run g base warps site rounds warp s := by
  induction n with
  | zero => rw [first]; exact ⟨nofun, nofun⟩
  | succ n before =>
    rcases moves n with same | ⟨warp, small, alive, from', ⟨visit, next⟩ | ⟨visit, next⟩⟩
    · rw [same]
      exact ⟨fun warp member => let ⟨s, low, came⟩ := before.1 warp member; ⟨s, by omega, came⟩,
        fun warp member => let ⟨s, low, went⟩ := before.2 warp member; ⟨s, by omega, went⟩⟩
    · have ended : (rounds (n + 1)).ended = (rounds n).ended := by
        rw [next, WarpRound.arrive]
        rcases settle_cases (warps := warps) { rounds n with arrived := (rounds n).arrived ++ [warp] } with same | ⟨-, same⟩ <;> rw [same]
      refine ⟨fun other member => ?_, fun other member => ?_⟩
      · rw [next, WarpRound.arrive] at member ⊢
        rcases settle_cases (warps := warps) { rounds n with arrived := (rounds n).arrived ++ [warp] } with same | ⟨-, same⟩ <;> rw [same] at member ⊢
        · rcases List.mem_append.mp member with old | new
          · obtain ⟨s, low, came⟩ := before.1 other old
            exact ⟨s, by omega, came⟩
          · cases List.mem_singleton.mp new
            exact ⟨n, by omega, from', visit, rfl, next⟩
        · cases member
      · rw [ended] at member
        obtain ⟨s, low, went⟩ := before.2 other member
        exact ⟨s, by omega, went⟩
    · refine ⟨fun other member => ?_, fun other member => ?_⟩
      · rw [next, WarpRound.exit] at member ⊢
        rcases settle_cases (warps := warps) { rounds n with ended := (rounds n).ended ++ [warp] } with same | ⟨-, same⟩ <;> rw [same] at member ⊢
        · obtain ⟨s, low, came⟩ := before.1 other member
          exact ⟨s, by omega, came⟩
        · cases member
      · have ended : (rounds (n + 1)).ended = (rounds n).ended ++ [warp] := by
          rw [next, WarpRound.exit]
          rcases settle_cases (warps := warps) { rounds n with ended := (rounds n).ended ++ [warp] } with same | ⟨-, same⟩ <;> rw [same]
        rw [ended] at member
        rcases List.mem_append.mp member with old | new
        · obtain ⟨s, low, went⟩ := before.2 other old
          exact ⟨s, by omega, went⟩
        · cases List.mem_singleton.mp new
          exact ⟨n, by omega, from', visit, next⟩

/-- When a round ends, each warp has arrived in it or has ended. -/
theorem round_full {rounds : Nat → WarpRound} (first : rounds 0 = {}) (moves : BarrierMoves program run g base warps site rounds) {n : Nat}
    (more : (rounds n).number < (rounds (n + 1)).number) (small : warp < warps) : ∃ s ≤ n,
    Came program run g base warps site rounds warp (rounds n).number s ∨ Went program run g base warps site rounds warp s := by
  obtain ⟨arrived, ended⟩ := came_or_went first moves n
  rcases moves n with same | ⟨other, _, -, from', ⟨visit, next⟩ | ⟨visit, next⟩⟩
  · rw [same] at more
    omega
  · have equal := next
    rw [WarpRound.arrive] at equal
    rcases settle_cases (warps := warps) { rounds n with arrived := (rounds n).arrived ++ [other] } with same | ⟨done, -⟩
    · rw [equal, same] at more
      exact (lt_irrefl _ more).elim
    rcases done.2 warp small with gone | here
    · obtain ⟨s, low, went⟩ := ended warp gone
      exact ⟨s, low.le, .inr went⟩
    · rcases List.mem_append.mp here with old | new
      · obtain ⟨s, low, came⟩ := arrived warp old
        exact ⟨s, low.le, .inl came⟩
      · cases List.mem_singleton.mp new
        exact ⟨n, le_rfl, .inl ⟨from', visit, rfl, next⟩⟩
  · have equal := next
    rw [WarpRound.exit] at equal
    rcases settle_cases (warps := warps) { rounds n with ended := (rounds n).ended ++ [other] } with same | ⟨done, -⟩
    · rw [equal, same] at more
      exact (lt_irrefl _ more).elim
    rcases done.2 warp small with gone | here
    · rcases List.mem_append.mp gone with old | new
      · obtain ⟨s, low, went⟩ := ended warp old
        exact ⟨s, low.le, .inr went⟩
      · cases List.mem_singleton.mp new
        exact ⟨n, le_rfl, .inr ⟨from', visit, next⟩⟩
    · obtain ⟨s, low, came⟩ := arrived warp here
      exact ⟨s, low.le, .inl came⟩

theorem NumberedRun.barrier (R : NumberedRun program run g base warps site) {rounds : Nat → WarpRound} (first : rounds 0 = {})
    (stands : ∀ n, LevelsStand warps (rounds n) (barOver run g base n) (barLevel run g base n) ∧
      Turn program run g base warps site n (rounds n) (rounds (n + 1))) : BarrierRun program run g base warps site rounds := by
  have rises : ∀ a b, a ≤ b → (rounds a).number ≤ (rounds b).number := fun a b before => by
    induction b, before using Nat.le_induction with
    | base => exact le_rfl
    | succ b _ step => exact step.trans (stands b).2.rises
  have leaves : ∀ warp < warps, ∀ (c : WarpRegs) (from' pc stop : Nat) (lane : Fin 64), c.At base → PlacedAt program pc (c.leave warp) stop →
      Rests g (site warp) pc (run from') → c.toWordRegs.Ready ((run from').wave g (site warp)).regs lane →
      let past (n : Nat) : Prop := Rests g (site warp) stop (run n) ∧ warp ∈ (rounds n).ended
      (∀ n, from' ≤ n → (∃ b ≤ n, past b) ∨ ((run n).wave g (site warp)).status = .running) ∧ (Machine.Fair program run → ∃ n, past n) := ?_
  have moves : BarrierMoves program run g base warps site rounds := fun n => by
    rcases (stands n).2 with ⟨same, -⟩ | ⟨warp, small, alive, -, from', visit⟩
    · exact .inl same
    · exact .inr ⟨warp, small, alive, from', visit.imp_right fun ⟨there, _, next⟩ => ⟨there, next⟩⟩
  refine ⟨first, moves, fun n more warp small => ?_, ?_, ?_, leaves, fun n warp small done => ?_⟩
  · obtain ⟨s, low, ⟨from', there⟩ | ⟨from', there⟩⟩ := round_full first moves more small
    · exact ⟨s, low, from', .inl there⟩
    · exact ⟨s, low, from', .inr there⟩
  · intro warp small c from' pc stop lane at_ placed rests ready past
    have levels := R.levels c at_
    have here : ¬barOver run g base from' warp := by
      have := R.last from' warp small (.inl ⟨c, pc, stop, lane, at_, placed, rests, ready, le_rfl, fun b low high => by omega⟩)
      unfold barOver
      omega
    let live := NotYet g (site warp) run from' stop
    have within : ∀ k, from' ≤ k → Lives live from' k → AtMostOne run g base warp from' k := fun k after lives =>
      (R.arrival_bound small at_ placed rests ready).inside (fun _ there => ⟨there.1, there.2.1, there.2.2.1⟩) after lives
    have early {q : Nat} (there : live q) : Lives live from' q := fun q' _ high b low high' => there b low (by omega)
    have course := Course.strip (during := fun _ => True) (ends := True) R.positive ((arrives_course (live := live)
      (ends := (∀ q, from' ≤ q → live q) ∧ True) at_.apart small (at_.bound R.bound) levels placed R.steps (R.alone small at_ from') rests ready here
        fun j after there => (stands j).1.nearby small (within j after (early there)) le_rfl (Nat.le_succ _)).weaken
          (goal' := fun m => Rests g (site warp) stop (run m) ∧ (Lives live from' m → past m)) (fun m _ there => ⟨there.1, fun lives => ?_⟩) fun _ _ _ _ => trivial)
    · refine ⟨fun n after => (course.safe n after).imp (fun ⟨b, _, before, there⟩ => ⟨b, before, there.2⟩) fun inside => inside.1.1, fun fair => ?_⟩
      obtain ⟨b, -, there⟩ := course.fair fair trivial
      exact ⟨b, there.2⟩
    · obtain ⟨rests₁, keeps₁, arrived⟩ := there
      obtain ⟨-, t, low, high, -, arrives, -⟩ := arrived lives
      exact ⟨rests₁, keeps₁, t, low, high, (R.arrives small at_ stands arrives).1⟩
  · intro warp small c from' pc top stop lane at_ placed waits' rests ready past
    have levels := R.levels c at_
    have bound := at_.bound R.bound
    have here : ¬barOver run g base from' warp := by
      have := R.last from' warp small (.inl ⟨c, pc, top, lane, at_, placed, rests, ready, le_rfl, fun b low high => by omega⟩)
      unfold barOver
      omega
    let live := NotYet g (site warp) run from' stop
    have within : ∀ k, from' ≤ k → Lives live from' k → AtMostOne run g base warp from' k := fun k after lives =>
      (R.sync_bound small at_ placed waits' rests ready).inside (fun _ there => there) after lives
    have early {q : Nat} (there : live q) : Lives live from' q := fun q' _ high b low high' => there b low (by omega)
    have near : ∀ j, from' ≤ j → live j → ∀ ticket, barLevel run g base from' warp ≤ ticket → ticket ≤ barLevel run g base from' warp + 1 →
        Nearby warps (barOver run g base j) (barLevel run g base j) ticket := fun j after there ticket low high =>
      (stands j).1.nearby small (within j after (early there)) low high
    let Ends : Prop := ∀ t, from' ≤ t → live t → ArrivesIn warps rounds warp t → ∃ later, (rounds t).number < (rounds later).number
    have course : Course program g (site warp) run from' stop (fun _ => True) ((∀ q, from' ≤ q → live q) ∧ Ends)
        fun m => Rests g (site warp) stop (run m) ∧ (Lives live from' m → past m) := by
      refine Course.append (arrives_course at_.apart small bound levels placed R.steps (R.alone small at_ from') rests ready here
        fun j after there => near j after there _ le_rfl (Nat.le_succ _)) (waits_rise _ _ _ waits') fun k₁ after₁ there => ?_
      obtain ⟨rests₁, keeps₁, arrived⟩ := there
      have ready₁ := ready.keep at_.apart.words keeps₁ (by clear * -; intro x; simp [WordRegs.vector]) at_.apart.below
      refine (waits (known := Lives live from' k₁) (ticket := barLevel run g base k₁ warp) at_.apart bound levels R.steps (List.range warps)
        (fun _ => List.mem_range.mp) k₁ top stop (R.alone small at_ k₁) waits' rests₁ ready₁ (fun lives => (arrived lives).1) fun lives j after there =>
          near j (after₁.trans after) there _ (within k₁ after₁ lives).2.1 (within k₁ after₁ lives).2.2).weaken (fun m after₂ there => ?_)
            (fun _ _ _ => trivial) fun ⟨never, ends⟩ => ?_
      · obtain ⟨rests₂, -, keeps₂, over₂⟩ := there
        refine ⟨rests₂, fun lives => ?_⟩
        have lives₁ := lives.part le_rfl after₂
        obtain ⟨-, t, low, high, -, arrives, same⟩ := arrived lives₁
        obtain ⟨arrivesIn, number⟩ := R.arrives small at_ stands arrives
        refine ⟨rests₂, (keeps₁.append keeps₂).mono (by clear * -; intro x; simp; tauto) (by clear * -; intro x; simp [WarpRegs.scalar]; tauto),
          t, low, by omega, arrivesIn, ?_⟩
        have ended := (stands m).1.ended_before small (within m (after₁.trans after₂) lives).1 fun other inside =>
          over₂ lives₁ (lives.part after₁ le_rfl) other (List.mem_range.mpr inside)
        omega
      · have lives₁ : Lives live from' k₁ := fun q low _ => never q low
        obtain ⟨-, t, low, -, -, arrives, same⟩ := arrived lives₁
        obtain ⟨arrivesIn, number⟩ := R.arrives small at_ stands arrives
        obtain ⟨later, ended⟩ := ends t low (never t low) arrivesIn
        refine ⟨lives₁, max later from', fun j after => ⟨never j (by omega), fun other inside => ((stands j).1.least inside).imp_right fun enough => ?_⟩⟩
        have := rises later j (by omega)
        omega
    have course := Course.strip (during := fun _ => True) R.positive (course.weaken (fun _ _ there => there) fun _ _ _ _ => trivial)
    refine ⟨fun n after => (course.safe n after).imp (fun ⟨b, _, before, there⟩ => ⟨b, before, there.2⟩) fun inside => inside.1.1, fun fair ends => ?_⟩
    obtain ⟨b, -, there⟩ := course.fair fair ends
    exact ⟨b, there.2⟩
  · obtain ⟨c, pc, stop, _, _, from', lane, _, at_, placed, -, -, after, rests, ready⟩ := R.ends n warp small done
    rcases (leaves warp small c from' pc stop lane at_ placed rests ready).1 n after with ⟨b, before, -, gone⟩ | running
    · have over : ∀ k, b ≤ k → barOver run g base k warp := fun k after => by
        induction k, after using Nat.le_induction with
        | base => exact (stands b).1.ended warp small gone
        | succ k _ step => exact ((R.levels c at_).stays k warp small step).1
      by_contra alive
      exact ((stands n).1.live warp small alive).1 (over n before)
    · rw [done] at running
      cases running
  · intro warp small c from' pc stop lane at_ placed rests ready past
    have levels := R.levels c at_
    have here : ¬barOver run g base from' warp := by
      have := R.last from' warp small (.inr ⟨c, pc, stop, lane, at_, placed, rests, ready, le_rfl, fun b low high => by omega⟩)
      unfold barOver
      omega
    have whole := leave_code_expected program g (site warp) run c (barOver run g base) (barLevel run g base) warps warp from' pc stop lane at_.apart
      R.positive small (at_.bound R.bound) placed R.steps levels rests ready here fun k after _ same => R.alone (live := fun _ => True) small at_ from' k after same trivial
    have gone : ∀ n, (Rests g (site warp) stop (run n) ∧ ∃ t, from' ≤ t ∧ t < n ∧ barOver run g base (t + 1) warp) → past n := by
      rintro n ⟨rests', t, -, before, over⟩
      have later : barOver run g base n warp := by
        have : ∀ k, t + 1 ≤ k → barOver run g base k warp := fun k after => by
          induction k, after using Nat.le_induction with
          | base => exact over
          | succ k _ step => exact (levels.stays k warp small step).1
        exact this n before
      refine ⟨rests', ?_⟩
      by_contra alive
      exact ((stands n).1.live warp small alive).1 later
    exact ⟨fun n after => (whole.1 n after).imp_left fun ⟨b, before, rests', t, low, high, over, _⟩ => ⟨b, before, gone b ⟨rests', t, low, high, over⟩⟩,
      fun fair => let ⟨b, rests', t, low, high, over, _⟩ := whole.2 fair; ⟨b, gone b ⟨rests', t, low, high, over⟩⟩⟩

theorem numbered_run_expected : NumberedRunExpected Group waves := fun _ _ _ _ _ _ R =>
  let ⟨rounds, first, stands⟩ := R.stands
  ⟨rounds, R.barrier first stands⟩

theorem BarrierRun.rises {rounds : Nat → WarpRound} (B : BarrierRun program run g base warps site rounds) {a b : Nat} (before : a ≤ b) :
    (rounds a).number ≤ (rounds b).number := by
  have settles (round : WarpRound) : round.number ≤ (round.settle warps).number := by
    rcases settle_cases (warps := warps) round with same | ⟨-, same⟩ <;> rw [same]
    exact Nat.le_succ _
  induction b, before using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ step =>
    refine step.trans ?_
    rcases B.moves b with same | ⟨warp, -, -, _, ⟨-, next⟩ | ⟨-, next⟩⟩
    · rw [same]
    · rw [next]; exact settles { rounds b with arrived := (rounds b).arrived ++ [warp] }
    · rw [next]; exact settles { rounds b with ended := (rounds b).ended ++ [warp] }

theorem shared_wave_expected : SharedWaveExpected Group waves := by
  intro program run g base warps site rounds B one small two small' shared c from' pc middle top stop lane at_ first second waits' rests ready past
  obtain ⟨safe, fair⟩ := B.arrival one small c from' pc middle lane at_ first rests ready
  -- From the second arrival on.
  have rest (k : Nat) (rests₁ : Rests g (site one) middle (run k)) (keeps₁ : c.Kept ((run from').wave g (site one)).regs ((run k).wave g (site one)).regs) :=
    B.sync two small' c k middle top stop lane at_ second waits' (shared ▸ rests₁)
      (shared ▸ ready.keep at_.apart.words keeps₁ (by clear * -; intro x; simp [WordRegs.vector]) at_.apart.below)
  have join {k n : Nat} (keeps₁ : c.Kept ((run from').wave g (site one)).regs ((run k).wave g (site one)).regs)
      (came : ∃ s, from' ≤ s ∧ s < k ∧ ArrivesIn warps rounds one s)
      (there : Rests g (site two) stop (run n) ∧ c.Kept ((run k).wave g (site two)).regs ((run n).wave g (site two)).regs ∧
        ∃ t, k ≤ t ∧ t < n ∧ ArrivesIn warps rounds two t ∧ (rounds t).number < (rounds n).number) : past n := by
    obtain ⟨s, low, high, arrives⟩ := came
    obtain ⟨rests₂, keeps₂, t, low', high', arrives', ended⟩ := there
    rw [← shared] at rests₂ keeps₂
    exact ⟨rests₂, (keeps₁.append keeps₂).mono (by clear * -; intro x; simp; tauto) (by clear * -; intro x; simp [WarpRegs.scalar]; tauto),
      s, t, low, by omega, high', arrives, arrives', (B.rises (by omega)).trans_lt ended, ended⟩
  refine ⟨fun n after => ?_, fun run_fair ends => ?_⟩
  · rcases safe n after with ⟨k, before, rests₁, keeps₁, came⟩ | running
    · rcases (rest k rests₁ keeps₁).1 n before with ⟨b, low, there⟩ | running
      · exact .inl ⟨b, low, join keeps₁ came there⟩
      · exact .inr (shared ▸ running)
    · exact .inr running
  · obtain ⟨k, rests₁, keeps₁, came⟩ := fair run_fair
    have later : from' ≤ k := let ⟨_, low, high, _⟩ := came; low.trans high.le
    obtain ⟨n, there⟩ := (rest k rests₁ keeps₁).2 run_fair fun t after lives arrives =>
      ends k t later after rests₁ (shared ▸ lives) arrives
    exact ⟨n, join keeps₁ came there⟩

end AMDGPU.Lowering.Rows
