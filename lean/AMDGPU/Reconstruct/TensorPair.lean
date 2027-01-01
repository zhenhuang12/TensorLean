import AMDGPU.Reconstruct.TensorAlloc
import AMDGPU.Reconstruct.TensorPairSpec

/-! Proofs for the operations of the allocator that two warps do together. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {live : Nat → Prop} {own : Space → Nat → Prop} {run : Nat → Machine Group waves} {lane : Fin 64} {c : PairRegs} {ends : Prop}

namespace PairRegs

/-- The registers that the code writes. -/
def vector (c : PairRegs) : List Nat := [c.addr, c.addr + 1, c.seen, c.fresh, c.old]

theorem Ready.keep {r r' : Regs} {n round target : Nat} {vregs sregs : List Nat} (apart : c.Apart) (ready : c.Ready r lane n round target)
    (keeps : Keeps r r' vregs sregs) (vector : vregs ⊆ c.vector) (scalar : sregs ⊆ c.toAllocRegs.scalar) : c.Ready r' lane n round target := by
  have blank : c.blank ∉ vregs := fun member => by
    have inside := vector member
    have kept := apart.alloc.kept
    have addr := apart.blank
    simp only [PairRegs.vector, AllocRegs.vector, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at inside kept
    clear * - inside kept addr
    omega
  have unit : c.unit ∉ vregs := fun member => apart.kept c.unit (by simp) (vector member)
  have target' : c.target ∉ vregs := fun member => apart.kept c.target (by simp) (vector member)
  refine ⟨fun other => ?_, by rw [keeps.1 _ blank]; exact ready.blank, by rw [keeps.1 _ unit]; exact ready.unit,
    by rw [keeps.1 _ target']; exact ready.target, ?_, ?_⟩
  · rw [keeps.sameExec fun index member => apart.alloc.below _ (scalar member)]
    exact ready.one other
  · rw [keeps.2 _ fun member => (List.nodup_cons.mp apart.alloc.scalars).1 (scalar member)]
    exact ready.count
  · rw [keeps.2 _ fun member => apart.want (scalar member)]
    exact ready.want

theorem aim_run (place : Nat) (small : place < 2 ^ 64) (r : Regs) (single : Single r lane) :
    ∃ r', Run (c.aim place) r r' ∧ wordPlace .global r' c.addr lane = place ∧ Keeps r r' [c.addr, c.addr + 1] [] := by
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := mov_literal c.addr (BitVec.ofNat 32 place) r
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := mov_literal (c.addr + 1) (BitVec.ofNat 32 (place / 2 ^ 32)) r₁
  refine ⟨r₂, run₁.append run₂, ?_, keeps₁.append keeps₂⟩
  have low := single.writes writes₁
  have high := (single.keep keeps₁ (by simp)).writes writes₂
  have low₂ : (r₂.vgpr c.addr)[lane] = BitVec.ofNat 32 place := (keeps₂.lane _ (by simp) lane).trans low
  change ((r₂.vgpr (c.addr + 1))[lane] ++ (r₂.vgpr c.addr)[lane]).toNat = place
  rw [high, low₂, BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := place / 2 ^ 32) (by omega),
    Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.mul_comm]
  omega

theorem place_keep {r r' : Regs} {addr : Nat} {vregs sregs : List Nat} (keeps : Keeps r r' vregs sregs) (low : addr ∉ vregs) (high : addr + 1 ∉ vregs) :
    wordPlace .global r' addr lane = wordPlace .global r addr lane := by
  simp only [wordPlace, keeps.1 _ low, keeps.1 _ high]

/-- The wait. The register `t` has the value of the word that ended it, which was seen at step `seen`. -/
theorem awaits {place pc stop k n round target : Nat} (apart : c.Apart) (small : place < 2 ^ 64) (placed : c.Awaits program place pc stop)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live own g i run k)
    (outside : ∀ byte, own .global byte → byte < place ∨ place + 4 ≤ byte) (rests : Rests g i pc (run k))
    (ready : c.Ready ((run k).wave g i).regs lane n round target) :
    Course program g i run k stop (fun m => Stay live own g run k m) (∃ reached, ∀ j, reached ≤ j → 512 * (round + 1) ≤ counter (run j) place) fun m =>
      Rests g i stop (run m) ∧ Stay live own g run k m ∧ Keeps ((run k).wave g i).regs ((run m).wave g i).regs [c.addr, c.addr + 1, c.old] [c.t] ∧
      ∃ seen, k ≤ seen ∧ seen < m ∧ 512 * (round + 1) ≤ counter (run seen) place ∧
        (((run m).wave g i).regs.sgpr c.t).toNat = counter (run seen) place := by
  obtain ⟨top, aim, branch, offset, size, body, fetch, back, rfl⟩ := placed
  have low := body.rises
  have temporaries : [c.addr, c.addr + 1, c.old] ⊆ c.vector ∧ [c.t] ⊆ c.toAllocRegs.scalar := by simp [PairRegs.vector, AllocRegs.scalar]
  obtain ⟨r₁, line, here, keeps₁⟩ := aim_run (c := c) place small ((run k).wave g i).regs ⟨ready.one⟩
  have old : c.old ≠ c.addr ∧ c.old ≠ c.addr + 1 := by
    have := apart.alloc.kept c.old (by simp [AllocRegs.vector])
    exact this.2
  let late (j : Nat) : Prop := ∀ j', j ≤ j' → 512 * (round + 1) ≤ counter (run j') place
  let state (j : Nat) : Prop := Rests g i top (run j) ∧ Stay live own g run k j ∧ wordPlace .global ((run j).wave g i).regs c.addr lane = place ∧
    Keeps ((run k).wave g i).regs ((run j).wave g i).regs [c.addr, c.addr + 1, c.old] [c.t]
  refine Course.append ((Course.line line steps alone aim rests rfl).weaken (fun _ _ there => there) fun _ _ kept => kept)
    (by omega) fun k₁ after₁ there => ?_
  obtain ⟨rests₁, regs₁, kept₁⟩ := there
  rw [← regs₁] at here keeps₁
  refine (Course.loop (late := late) (state := state) (fun j after there => ?_) ⟨rests₁, kept₁, here, keeps₁.mono (by simp) (by simp)⟩).weaken
    (fun _ _ there => there) (fun _ _ kept => kept) fun ⟨reached, all⟩ => ⟨reached, fun j from_ j' later => all j' (from_.trans later)⟩
  obtain ⟨rests₂, kept₂, here₂, keeps₂⟩ := there
  have ready₂ := ready.keep apart keeps₂ temporaries.1 temporaries.2
  obtain ⟨middle, atom, compare⟩ := body.split
  have low' := compare.rises
  refine Course.append ((Course.apart (space := .global) (data := c.blank) (compare := 0) (op := .add) (dst := some c.old) steps
    (alone.later (by omega)) atom rests₂ ready₂.one here₂ outside).weaken (fun _ _ there => there) fun _ _ kept => kept₂.trans kept)
    (by omega) fun k₃ after₃ there => ?_
  obtain ⟨rests₃, kept₃, seen, from_, before, -, look, regs₃⟩ := there
  have keeps₃ := look.keeps
  have value := look.old _ rfl
  rw [← regs₃] at keeps₃ value
  have all₃ := (keeps₂.append keeps₃).mono (v' := [c.addr, c.addr + 1, c.old]) (s' := [c.t]) (by clear * -; intro x; simp) (by simp)
  have ready₃ := ready.keep apart all₃ temporaries.1 temporaries.2
  have here₃ : wordPlace .global ((run k₃).wave g i).regs c.addr lane = place := by
    exact (place_keep keeps₃ (by simpa using old.1.symm) (by simpa using old.2.symm)).trans here₂
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := lane_step c.t c.old ((run k₃).wave g i).regs lane ready₃.one
  obtain ⟨r₅, run₅, flag, keeps₅⟩ := scalar_compare .ltU32 (.reg c.t) (.reg c.want) r₄
  have kept₃ := kept₂.trans kept₃
  refine Course.append ((Course.line (run₄.append run₅) steps (alone.later (by omega)) compare rests₃ rfl).weaken (fun _ _ there => there)
    fun _ _ kept => kept₃.trans kept) (by omega) fun k₅ after₅ there => ?_
  obtain ⟨rests₅, regs₅, kept₅⟩ := there
  have kept₅ := kept₃.trans kept₅
  refine (Course.branch steps (alone.later (by omega)) fetch rests₅).weaken (fun m after₆ there => ?_) fun _ _ kept => kept₅.trans kept
  obtain ⟨later, rests₆, regs₆, kept₆⟩ := there
  have kept₆ := kept₅.trans kept₆
  have wantT : c.want ≠ c.t := fun same => apart.want (by rw [same]; simp [AllocRegs.scalar])
  have t₅ : ((run m).wave g i).regs.sgpr c.t = (run seen).global.read place := by
    rw [regs₆, regs₅, keeps₅.2 _ (by simp), value₄, value]
    rfl
  have all₅ := (all₃.append (keeps₄.append keeps₅)).mono (v' := [c.addr, c.addr + 1, c.old]) (s' := [c.t]) (by clear * -; intro x; simp)
    (by clear * -; intro x; simp)
  rw [← regs₅, ← regs₆] at all₅
  have want : (r₄.sgpr c.want).toNat = 512 * (round + 1) := by rw [keeps₄.2 _ (by simpa using wantT)]; exact ready₃.want
  have flag' : ((run k₅).wave g i).regs.scc = true ↔ counter (run seen) place < 512 * (round + 1) := by
    rw [regs₅, flag]
    change BitVec.ult (r₄.sgpr c.t) (r₄.sgpr c.want) = true ↔ _
    rw [ult_nat, want, value₄, value]
    rfl
  refine ⟨by omega, ?_⟩
  cases scc : ((run k₅).wave g i).regs.scc with
  | false =>
    rw [scc] at rests₆ flag'
    refine .inl ⟨rests₆, kept₆, all₅, seen, by omega, by omega, ?_, congrArg BitVec.toNat t₅⟩
    exact Nat.not_lt.mp fun less => absurd (flag'.mpr less) (by decide)
  | true =>
    rw [scc] at rests₆
    refine .inr ⟨⟨by rw [← back]; exact rests₆, kept₆, ?_, all₅⟩, fun late' => ?_⟩
    · rw [regs₆, regs₅]
      exact (place_keep (keeps₄.append keeps₅) (by simp) (by simp)).trans here₃
    · have := flag'.mp scc
      have := late' seen (by omega)
      omega

/-- The store of the column to LDS. The bytes of `own` in global memory stay. -/
theorem delivers {source pc stop k target : Nat} (apart : c.Apart) (placed : PlacedAt program pc (c.deliver source) stop)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live own g i run k) (owns : Owns own .lds target)
    (rests : Rests g i pc (run k)) (single : Single ((run k).wave g i).regs lane) (here : (((run k).wave g i).regs.vgpr c.target)[lane].toNat = target) :
    Course program g i run k stop (fun m => Stay live (fun space byte => space = .global ∧ own space byte) g run k m) ends fun m => Rests g i stop (run m) ∧
      Stay live (fun space byte => space = .global ∧ own space byte) g run k m ∧ (Lives live k m → ((run m).lds g).read target = ((run k).wave g i).regs.sgpr source) := by
  obtain ⟨middle, mov, swap⟩ := placed.split
  have low := swap.rises
  obtain ⟨r, line, value, keeps⟩ := mov_scalar c.fresh source ((run k).wave g i).regs
  have some_ := single.writes value
  refine Course.append ((Course.line line steps alone mov rests rfl).weaken (fun _ _ there => there) fun _ _ kept => kept.fewer fun _ _ inside => inside.2)
    (by omega) fun k₁ after₁ there => ?_
  obtain ⟨rests₁, regs₁, kept₁⟩ := there
  rw [← regs₁] at some_ keeps
  have away : c.target ≠ c.fresh := fun same => apart.kept c.target (by simp) (by simp [same])
  have place : wordPlace .lds ((run k₁).wave g i).regs c.target lane = target := by
    rw [← here]
    exact congrArg BitVec.toNat (keeps.lane _ (by simpa using away) lane)
  have all : ∀ m t, Took live own g run k₁ m t (Lands g i .lds target lane .swap none (((run k₁).wave g i).regs.vgpr c.fresh)[lane]
      (AtomicOp.compared .swap ((run k₁).wave g i).regs 0 lane) ((run k₁).wave g i).regs) →
      Stay live (fun space byte => space = .global ∧ own space byte) g run k m := fun m t took =>
    (((kept₁.trans took.first).fewer fun _ _ inside => inside.2).next fun _ => took.lands.step.same fun byte inside => absurd inside.1 (by decide)).trans
      (took.last.fewer fun _ _ inside => inside.2)
  refine (Course.atom (space := .lds) (data := c.fresh) (compare := 0) (op := .swap) (dst := none) steps (alone.later after₁) swap rests₁
    (single.keep keeps (by simp)).one place).weaken (fun m after₂ there => ?_) fun m _ there => there.elim (fun kept => (kept₁.trans kept).fewer
      fun _ _ inside => inside.2) fun ⟨t, took⟩ => all m t took
  obtain ⟨rests₂, t, took, -⟩ := there
  refine ⟨rests₂, all m t took, fun lives => ?_⟩
  have := took.last.read (space := .lds) owns took.last.le le_rfl (lives.part (by have := took.after; omega) le_rfl)
  exact (this.trans took.lands.step.place.1).trans some_

/-- The operation in both CTAs, at step `t`. -/
theorem works {op : AllocOp} {pc stop k n held round target : Nat} (apart : c.Apart) (valid : ValidColumns n) (placed : c.Works program op pc stop)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live own g i run k)
    (outside : ∀ byte, own .global byte → byte < c.columns ∨ c.columns + 4 ≤ byte) (rests : Rests g i pc (run k))
    (ready : c.Ready ((run k).wave g i).regs lane n round target) (small : held < 512)
    (holds : op = .dealloc → (((run k).wave g i).regs.sgpr c.best).toNat = held) :
    Course program g i run k stop (fun m => Stay live own g run k m) (op = .alloc → Settles run none c.columns n) fun m =>
      Rests g i stop (run m) ∧ Stay live own g run k m ∧ Keeps ((run k).wave g i).regs ((run m).wave g i).regs c.vector c.toAllocRegs.scalar ∧
      ∃ t, k ≤ t ∧ t ≤ m ∧ (((run m).wave g i).regs.sgpr c.best).toNat < 512 ∧
        (512 * (round + 1) ≤ counter (run t) c.ask → PairStep c op run n held round t (((run m).wave g i).regs.sgpr c.best).toNat) := by
  have inside : c.toAllocRegs.vector ⊆ c.vector := by clear * -; intro x; simp [AllocRegs.vector, PairRegs.vector]; tauto
  have places := apart.words c.columns (by simp)
  cases op with
  | alloc =>
    obtain ⟨word, aim, alloc⟩ := placed
    have low : word ≤ stop := by
      obtain ⟨exit, ⟨branch, offset, size, body, -, -, rfl⟩, last⟩ := alloc
      have := body.rises
      have := last.rises
      omega
    obtain ⟨r, line, here, keeps⟩ := aim_run (c := c) c.columns places ((run k).wave g i).regs ⟨ready.one⟩
    refine Course.append ((Course.line line steps alone aim rests rfl).weaken (fun _ _ there => there) fun _ _ kept => kept) low fun k₁ after₁ there => ?_
    obtain ⟨rests₁, regs₁, kept₁⟩ := there
    rw [← regs₁] at here keeps
    have ready₁ := ready.keep apart keeps (by simp [PairRegs.vector]) (by simp)
    refine (allocates apart.alloc valid alloc steps (alone.later after₁) outside rests₁ ⟨ready₁.one, ready₁.blank, here, ready₁.count⟩).weaken
      (fun m after₂ there => ?_) (fun _ _ kept => kept₁.trans kept) fun settles => settles rfl
    obtain ⟨rests₂, kept₂, t, all⟩ := there
    refine ⟨rests₂, kept₁.trans kept₂, (keeps.append all.keeps).mono (by clear * -; intro x; simp [AllocRegs.vector, PairRegs.vector]) (by simp), t,
      by have := all.after; omega, by have := all.before; omega, all.first, fun came => ⟨came, fun _ => all.lds, fun _ => all.other, fun _ live columns _ => ?_⟩⟩
    obtain ⟨lowest, after⟩ := all.columns live columns
    exact ⟨_, ⟨lowest, rfl⟩, after⟩
  | dealloc =>
    obtain ⟨units, known, rfl⟩ := valid.units
    change PlacedAt program pc _ _ at placed
    unfold AllocRegs.free at placed
    obtain ⟨word, aim, placed⟩ := placed.split
    obtain ⟨swap, clear', atom⟩ := placed.split
    have low₁ := clear'.rises
    have low₂ := atom.rises
    obtain ⟨r, line, here, keeps⟩ := aim_run (c := c) c.columns places ((run k).wave g i).regs ⟨ready.one⟩
    refine Course.append ((Course.line line steps alone aim rests rfl).weaken (fun _ _ there => there) fun _ _ kept => kept) (by omega)
      fun k₁ after₁ there => ?_
    obtain ⟨rests₁, regs₁, kept₁⟩ := there
    rw [← regs₁] at here keeps
    have ready₁ := ready.keep apart keeps (by simp [PairRegs.vector]) (by simp)
    obtain ⟨r₂, line₂, fresh, ready₂, keeps₂⟩ := AllocRegs.free_run (which := none) apart.alloc known ((run k₁).wave g i).regs
      ⟨ready₁.one, ready₁.blank, here, ready₁.count⟩
    refine Course.append ((Course.line line₂ steps (alone.later after₁) clear' rests₁ rfl).weaken (fun _ _ there => there) fun _ _ kept => kept₁.trans kept)
      (by omega) fun k₂ after₂ there => ?_
    obtain ⟨rests₂, regs₂, kept₂⟩ := there
    have kept₂ := kept₁.trans kept₂
    rw [← regs₂] at fresh ready₂ keeps₂
    have same : ((run k₂).wave g i).regs.sgpr c.best = ((run k).wave g i).regs.sgpr c.best := by
      obtain ⟨-, ⟨-, bm, bl, bt, bu⟩, -⟩ := apart.alloc.scalar
      rw [keeps₂.2 _ (by simp [bm, bl, bt, bu]), keeps.2 _ (by simp)]
    refine (Course.apart (space := .global) (data := c.fresh) (compare := 0) (op := .and) (dst := none) steps (alone.later (by omega)) atom rests₂ ready₂.one
      ready₂.place outside).weaken (fun m after₃ there => ?_) fun _ _ kept => kept₂.trans kept
    obtain ⟨rests₃, kept₃, t, from_, before, -, land, regs₃⟩ := there
    have keeps₃ := land.keeps
    rw [← regs₃] at keeps₃
    have step := land.step
    have first : (((run m).wave g i).regs.sgpr c.best).toNat = held := by rw [keeps₃.2 _ (by simp), same]; exact holds rfl
    refine ⟨rests₃, kept₂.trans kept₃, ((keeps.append keeps₂).append keeps₃).mono (by clear * -; intro x; simp [PairRegs.vector]; tauto)
      (by clear * -; intro x; simp [AllocRegs.scalar]; tauto), t, by omega, by omega, by omega, fun came => ⟨came, fun _ => ?_, fun _ => step.place.2,
        fun _ live columns live' => ?_⟩⟩
    · funext h
      by_cases equal : h = g
      · rw [equal]
        exact step.other .lds (by decide)
      · exact step.groups h equal
    · rw [first]
      refine ⟨_, ⟨rfl, rfl⟩, columns.free (which := none) known (fun rank _ => live' rfl rank) fun p small' start => step.place.1.trans ?_⟩
      have start' : (((run k₁).wave g i).regs.sgpr c.best).toNat = 32 * p := by rw [keeps.2 _ (by simp), holds rfl, start]
      rw [fresh p small' start']
      rfl
  | relinquish =>
    change PlacedAt program pc _ _ at placed
    obtain ⟨r, line, value, keeps⟩ := smov_step c.best (.lit 0) ((run k).wave g i).regs
    refine (Course.line line steps alone placed rests rfl).weaken (fun m after there => ?_) fun _ _ kept => kept
    obtain ⟨rests₁, regs₁, kept₁⟩ := there
    rw [← regs₁] at value keeps
    refine ⟨rests₁, kept₁, keeps.mono (by simp) (by simp [AllocRegs.scalar]), k, le_rfl, after, by rw [value]; exact Nat.zero_lt_succ 511, fun came => ⟨came, ?_, ?_, ?_⟩⟩ <;>
      exact fun never => absurd rfl never

theorem rises_from {word : Nat} (rises : ∀ k, counter (run k) word ≤ counter (run (k + 1)) word) {a b : Nat} (before : a ≤ b) :
    counter (run a) word ≤ counter (run b) word := by
  induction b, before using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ step => exact step.trans (rises b)

/-- At step `m` the leader has answered. The operation took effect at step `t`, and the answer came at step `s`. -/
structure Answer (c : PairRegs) (op : AllocOp) (run : Nat → Machine Group waves) (n held round goLead m t s first : Nat) : Prop where
  low : goLead ≤ t
  order : t ≤ s ∧ s < m
  small : first < 512
  step : PairStep c op run n held round t first
  before : ∀ j, goLead ≤ j → j ≤ s → counter (run j) c.answer < 512 * (round + 1)
  after : ∀ j, s < j → j ≤ m → counter (run j) c.answer = 512 * (round + 1) + first

theorem Answer.unique {op : AllocOp} {n held round goLead m t s first m' t' s' first' : Nat} (a : Answer c op run n held round goLead m t s first)
    (b : Answer c op run n held round goLead m' t' s' first') : s = s' ∧ first = first' := by
  have order := a.order
  have order' := b.order
  have low := a.low
  have low' := b.low
  have same : s = s' := by
    rcases Nat.lt_trichotomy s s' with less | same | more
    · have := a.after (s + 1) (by omega) (by omega)
      have := b.before (s + 1) (by omega) (by omega)
      omega
    · exact same
    · have := b.after (s' + 1) (by omega) (by omega)
      have := a.before (s' + 1) (by omega) (by omega)
      omega
  refine ⟨same, ?_⟩
  have := a.after (s + 1) (by omega) (by omega)
  have := b.after (s + 1) (by omega) (by omega)
  omega

/-- The bytes that only the leader writes, and only the follower. -/
def Two (word target : Nat) (space : Space) (byte : Nat) : Prop := WordAt .global word space byte ∨ WordAt .lds target space byte

theorem two_global (word target : Nat) : Owns (Two word target) .global word := fun k small => .inl ⟨rfl, by omega, by omega⟩
theorem two_lds (word target : Nat) : Owns (Two word target) .lds target := fun k small => .inr ⟨rfl, by omega, by omega⟩

theorem two_apart {word target place : Nat} (apart : word + 4 ≤ place ∨ place + 4 ≤ word) :
    ∀ byte, Two word target .global byte → byte < place ∨ place + 4 ≤ byte := by
  rintro byte (⟨-, low, high⟩ | ⟨never, -⟩)
  · omega
  · cases never

theorem leads {op : AllocOp} {pc stop k n held round target : Nat} (apart : c.Apart) (valid : ValidColumns n) (placed : c.Leads program op pc stop)
    (wide : 512 * (round + 2) ≤ 2 ^ 32) (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live (Two c.answer target) g i run k)
    (rests : Rests g i pc (run k)) (ready : c.Ready ((run k).wave g i).regs lane n round target) (small : held < 512)
    (holds : op = .dealloc → (((run k).wave g i).regs.sgpr c.best).toNat = held) (low : counter (run k) c.answer < 512 * (round + 1))
    (rises : ∀ k, counter (run k) c.ask ≤ counter (run (k + 1)) c.ask) :
    Course program g i run k stop
      (fun m => Lives live k m → (∀ j, k ≤ j → j ≤ m → counter (run j) c.answer < 512 * (round + 1)) ∨ ∃ t s first, Answer c op run n held round k m t s first)
      ((∃ reached, ∀ j, reached ≤ j → 512 * (round + 1) ≤ counter (run j) c.ask) ∧ (op = .alloc → Settles run none c.columns n)) fun m =>
      Rests g i stop (run m) ∧ (Lives live k m → ∃ t s first, Answer c op run n held round k m t s first ∧
        (op = .alloc → (((run m).lds g).read target).toNat = first)) := by
  obtain ⟨middle, work, last, wait, doing, answer, closing⟩ := placed
  have words := apart.words
  have places := apart.places
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at places words
  obtain ⟨⟨askAnswer, askColumns⟩, answerColumns, -⟩ := places
  obtain ⟨askSmall, answerSmall, -⟩ := words
  have owns := two_global c.answer target
  have early : ∀ m, Stay live (Two c.answer target) g run k m → Lives live k m → ∀ j, k ≤ j → j ≤ m →
      counter (run j) c.answer < 512 * (round + 1) := fun m stay lives j after before => by
    have := congrArg BitVec.toNat (stay.read (space := .global) owns after before (lives.part le_rfl before))
    change counter (run j) c.answer = counter (run k) c.answer at this
    omega
  have rise₁ : middle ≤ work := by
    cases op with
    | alloc =>
      obtain ⟨word, aim, exit, ⟨branch, offset, size, body, -, -, rfl⟩, last⟩ := doing
      have := aim.rises
      have := body.rises
      have := last.rises
      omega
    | dealloc => exact doing.rises
    | relinquish => exact doing.rises
  have rise₂ := answer.rises
  have rise₃ := closing.rises
  refine Course.append ((awaits apart askSmall wait steps alone (two_apart (by omega)) rests ready).weaken (fun _ _ there => there)
    (fun m _ kept lives => .inl (early m kept lives)) And.left) (by omega) fun k₁ after₁ there => ?_
  obtain ⟨rests₁, kept₁, keeps₁, seen, from₁, before₁, came, -⟩ := there
  have sub₁ : [c.addr, c.addr + 1, c.old] ⊆ c.vector ∧ [c.t] ⊆ c.toAllocRegs.scalar := by simp [PairRegs.vector, AllocRegs.scalar]
  have ready₁ := ready.keep apart keeps₁ sub₁.1 sub₁.2
  obtain ⟨-, ⟨-, -, -, bt, -⟩, -⟩ := apart.alloc.scalar
  refine Course.append ((works apart valid doing steps (alone.later after₁) (two_apart (by omega)) rests₁ ready₁ small fun is => by
    rw [keeps₁.2 _ (by simp [bt])]; exact holds is).weaken (fun _ _ there => there) (fun m _ kept lives => .inl (early m (kept₁.trans kept) lives)) And.right)
    (by omega) fun k₂ after₂ there => ?_
  obtain ⟨rests₂, kept₂, keeps₂, t, from₂, before₂, first, step⟩ := there
  have kept₂ := kept₁.trans kept₂
  have ready₂ := ready₁.keep apart keeps₂ (List.Subset.refl _) (List.Subset.refl _)
  have step := step (came.trans (rises_from rises (by omega)))
  generalize column : (((run k₂).wave g i).regs.sgpr c.best).toNat = col at first step
  obtain ⟨swap, line, atom⟩ := answer.split
  have rise₄ := atom.rises
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := scalar_step .addU32 c.t (.reg c.best) (.reg c.want) ((run k₂).wave g i).regs
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := mov_scalar c.fresh c.t r₃
  have single₂ : Single ((run k₂).wave g i).regs lane := ⟨ready₂.one⟩
  have single₃ := single₂.keep keeps₃ (by simpa using apart.alloc.below c.t (by simp [AllocRegs.scalar]))
  have single₄ := single₃.keep keeps₄ (by simp)
  obtain ⟨r₅, run₅, here, keeps₅⟩ := aim_run (c := c) c.answer answerSmall r₄ single₄
  have freshAddr : c.fresh ≠ c.addr ∧ c.fresh ≠ c.addr + 1 := (apart.alloc.kept c.fresh (by simp [AllocRegs.vector])).2
  have fresh : (r₅.vgpr c.fresh)[lane].toNat = 512 * (round + 1) + col := by
    rw [keeps₅.lane _ (by simpa using freshAddr) lane, single₃.writes value₄, value₃]
    change (((run k₂).wave g i).regs.sgpr c.best + ((run k₂).wave g i).regs.sgpr c.want).toNat = _
    rw [BitVec.toNat_add, column, ready₂.want, Nat.mod_eq_of_lt (by omega)]
    omega
  have keeps := ((keeps₃.append keeps₄).append keeps₅).mono (v' := c.vector) (s' := c.toAllocRegs.scalar)
    (by clear * -; intro x; simp [PairRegs.vector]; tauto) (by clear * -; intro x; simp [AllocRegs.scalar]; tauto)
  have best₅ : r₅.sgpr c.best = ((run k₂).wave g i).regs.sgpr c.best := by
    rw [keeps₅.2 _ (by simp), keeps₄.2 _ (by simp), keeps₃.2 _ (by simp [bt])]
  have ready₅ := ready₂.keep apart keeps (List.Subset.refl _) (List.Subset.refl _)
  refine Course.append ((Course.line ((run₃.append run₄).append run₅) steps (alone.later (by omega)) line rests₂ rfl).weaken (fun _ _ there => there)
    fun m _ kept lives => .inl (early m (kept₂.trans kept) lives)) (by omega) fun k₃ after₃ there => ?_
  obtain ⟨rests₃, regs₃, kept₃⟩ := there
  have kept₃ := kept₂.trans kept₃
  rw [← regs₃] at here fresh best₅ ready₅
  have answered : ∀ m s, Took live (Two c.answer target) g run k₃ m s (Lands g i .global c.answer lane .swap none (((run k₃).wave g i).regs.vgpr c.fresh)[lane]
      (AtomicOp.compared .swap ((run k₃).wave g i).regs 0 lane) ((run k₃).wave g i).regs) → Lives live k m →
      Answer c op run n held round k m t s col := fun m s took lives => by
    refine ⟨by omega, ⟨by have := took.after; omega, took.before⟩, first, step, early s (kept₃.trans took.first)
      (lives.part le_rfl (Nat.le_of_lt took.before)), fun j after before => ?_⟩
    have := congrArg BitVec.toNat ((took.last.read (space := .global) owns after before (lives.part (by have := took.after; omega) before)).trans took.lands.step.place.1)
    exact this.trans fresh
  refine Course.append ((Course.atom (space := .global) (data := c.fresh) (compare := 0) (op := .swap) (dst := none) steps (alone.later (by omega)) atom
    rests₃ ready₅.one here).weaken (fun _ _ there => there) fun m _ there lives => there.elim
      (fun kept => .inl (early m (kept₃.trans kept) lives)) fun ⟨s, took⟩ => .inr ⟨t, s, col, answered m s took lives⟩) (by omega) fun k₄ after₄ there => ?_
  obtain ⟨rests₄, s, took, regs₄⟩ := there
  have done := answered k₄ s took
  have keeps₄' := took.lands.keeps
  rw [← regs₄] at keeps₄'
  have more : ∀ m, Stay live (fun space byte => space = .global ∧ Two c.answer target space byte) g run k₄ m → Lives live k m →
      Answer c op run n held round k m t s col := fun m stay lives =>
    have done := done (lives.part le_rfl stay.le)
    ⟨done.low, ⟨done.order.1, by have := done.order.2; have := stay.le; omega⟩, first, step, done.before, fun j after before => by
      rcases Nat.lt_or_ge k₄ j with late | soon
      · have := congrArg BitVec.toNat (stay.read (space := .global) (fun k small => ⟨rfl, owns k small⟩) (Nat.le_of_lt late) before
          (lives.part (by omega) before))
        exact this.trans (done.after k₄ took.before le_rfl)
      · exact done.after j after soon⟩
  by_cases is : op = .alloc
  · rw [ite_eq_left is] at closing
    have ready₆ := ready₅.keep apart keeps₄' (by simp) (by simp)
    refine (delivers apart closing steps (alone.later (by omega)) (two_lds c.answer target) rests₄ ⟨ready₆.one⟩ ready₆.target).weaken (fun m after₅ there => ?_)
      fun m _ kept lives => .inr ⟨t, s, col, more m kept lives⟩
    obtain ⟨rests₅, kept₅, stored⟩ := there
    refine ⟨rests₅, fun lives => ⟨t, s, col, more m kept₅ lives, fun _ => ?_⟩⟩
    rw [stored (lives.part (by omega) le_rfl), keeps₄'.2 _ (by simp), best₅]
    exact column
  · rw [ite_eq_right is] at closing
    cases closing
    exact ⟨fun m later => .inl ⟨k₄, le_rfl, later, rests₄, fun lives => ⟨t, s, col, done lives, fun never => absurd never is⟩⟩,
      fun _ _ => ⟨k₄, le_rfl, rests₄, fun lives => ⟨t, s, col, done lives, fun never => absurd never is⟩⟩⟩

/-- The arrival of the follower. -/
theorem signals {pc stop k n round target : Nat} (apart : c.Apart)
    (placed : PlacedAt program pc (c.aim c.ask ++ [.atomic .add none (.global c.addr 0) c.unit 0, waitAll]) stop) (wide : 512 * (round + 2) ≤ 2 ^ 32)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live (Two c.ask target) g i run k) (rests : Rests g i pc (run k))
    (ready : c.Ready ((run k).wave g i).regs lane n round target) (ask : counter (run k) c.ask = 512 * round) :
    Course program g i run k stop (fun _ => True) ends fun m => Rests g i stop (run m) ∧ (Lives live k m → counter (run m) c.ask = 512 * (round + 1)) ∧
      Keeps ((run k).wave g i).regs ((run m).wave g i).regs [c.addr, c.addr + 1] [] := by
  obtain ⟨middle, line, atom⟩ := placed.split
  have low := atom.rises
  have owns := two_global c.ask target
  obtain ⟨r, run₁, here, keeps⟩ := aim_run (c := c) c.ask (apart.words _ (by simp)) ((run k).wave g i).regs ⟨ready.one⟩
  refine Course.append ((Course.line run₁ steps alone line rests rfl).weaken (fun _ _ there => there) fun _ _ _ => trivial) (by omega)
    fun k₁ after₁ there => ?_
  obtain ⟨rests₁, regs₁, kept₁⟩ := there
  rw [← regs₁] at here keeps
  have ready₁ := ready.keep apart keeps (by simp [PairRegs.vector]) (by simp)
  refine (Course.atom (space := .global) (data := c.unit) (compare := 0) (op := .add) (dst := none) steps (alone.later after₁) atom rests₁ ready₁.one
    here).weaken (fun m after₂ there => ?_) fun _ _ _ => trivial
  obtain ⟨rests₂, t, took, regs₂⟩ := there
  have keeps₂ := took.lands.keeps
  rw [← regs₂] at keeps₂
  refine ⟨rests₂, fun lives => ?_, (keeps.append keeps₂).mono (by simp) (by simp)⟩
  have old : counter (run t) c.ask = 512 * round :=
    (congrArg BitVec.toNat ((kept₁.trans took.first).read (space := .global) owns (kept₁.trans took.first).le le_rfl
      (lives.part le_rfl (Nat.le_of_lt took.before)))).trans ask
  have new := congrArg BitVec.toNat ((took.last.read (space := .global) owns took.last.le le_rfl
    (lives.part (by have := took.after; omega) le_rfl)).trans took.lands.step.place.1)
  refine new.trans ?_
  rw [ready₁.unit]
  change ((run t).global.read c.ask + 512#32).toNat = _
  rw [BitVec.toNat_add]
  change (counter (run t) c.ask + 512) % 2 ^ 32 = _
  rw [old, Nat.mod_eq_of_lt (by omega)]
  omega

/-- The follower is past the operation at step `m`, after it has seen the answer. -/
def Taken (c : PairRegs) (op : AllocOp) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (round goFollow target m : Nat) : Prop :=
  ∃ seen, goFollow ≤ seen ∧ seen < m ∧ 512 * (round + 1) ≤ counter (run seen) c.answer ∧
    counter (run seen) c.ask ≤ 512 * (round + 1) ∧
    (op = .alloc → (((run m).lds g).read target).toNat = counter (run seen) c.answer - 512 * (round + 1))

theorem follows {known : Prop} {op : AllocOp} {middle last stop k n round target : Nat} (apart : c.Apart) (wait : c.Awaits program c.answer middle last)
    (closing : PlacedAt program last (if op = .alloc then [.sop2 .subU32 c.t (.reg c.t) (.reg c.want)] ++ c.deliver c.t else []) stop)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live (Two c.ask target) g i run k) (rests : Rests g i middle (run k))
    (ready : c.Ready ((run k).wave g i).regs lane n round target) (ask : known → counter (run k) c.ask = 512 * (round + 1)) :
    Course program g i run k stop (fun _ => True) (∃ reached, ∀ j, reached ≤ j → 512 * (round + 1) ≤ counter (run j) c.answer)
      fun m => Rests g i stop (run m) ∧ (known → Lives live k m → Taken c op g i run round k target m) := by
  have places := apart.places
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at places
  have owns := two_global c.ask target
  have rise := closing.rises
  obtain ⟨top, aim, branch, offset, size, body, fetch, back, last'⟩ := id wait
  refine Course.append ((awaits apart (apart.words _ (by simp)) wait steps alone (two_apart (by omega)) rests ready).weaken (fun _ _ there => there)
    fun _ _ _ => trivial) rise fun k₁ after₁ there => ?_
  obtain ⟨rests₁, kept₁, keeps₁, seen, from₁, before₁, came, value⟩ := there
  have ask' : known → Lives live k k₁ → counter (run seen) c.ask ≤ 512 * (round + 1) := fun is lives => by
    have := congrArg BitVec.toNat (kept₁.read (space := .global) owns from₁ (Nat.le_of_lt before₁) (lives.part le_rfl (Nat.le_of_lt before₁)))
    exact (this.trans (ask is)).le
  by_cases is : op = .alloc
  · rw [ite_eq_left is] at closing
    obtain ⟨middle', line, deliver⟩ := closing.split
    have rise' := deliver.rises
    have ready₁ := ready.keep apart keeps₁ (by simp [PairRegs.vector]) (by simp [AllocRegs.scalar])
    obtain ⟨r, run₂, value₂, keeps₂⟩ := scalar_step .subU32 c.t (.reg c.t) (.reg c.want) ((run k₁).wave g i).regs
    refine Course.append ((Course.line run₂ steps (alone.later after₁) line rests₁ rfl).weaken (fun _ _ there => there) fun _ _ _ => trivial) rise'
      fun k₂ after₂ there => ?_
    obtain ⟨rests₂, regs₂, -⟩ := there
    rw [← regs₂] at value₂ keeps₂
    have ready₂ := ready₁.keep apart keeps₂ (by simp) (by simp [AllocRegs.scalar])
    refine (delivers apart deliver steps (alone.later (by omega)) (two_lds c.ask target) rests₂ ⟨ready₂.one⟩ ready₂.target).weaken (fun m after₃ there => ?_)
      fun _ _ _ => trivial
    obtain ⟨rests₃, -, stored⟩ := there
    refine ⟨rests₃, fun known' lives => ⟨seen, from₁, by omega, came, ask' known' (lives.part le_rfl (by omega)), fun _ => ?_⟩⟩
    rw [stored (lives.part (by omega) le_rfl), value₂]
    change (((run k₁).wave g i).regs.sgpr c.t - ((run k₁).wave g i).regs.sgpr c.want).toNat = _
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [value, ready₁.want]; exact came)), value, ready₁.want]
  · rw [ite_eq_right is] at closing
    cases closing
    have done : Rests g i last (run k₁) ∧ (known → Lives live k k₁ → Taken c op g i run round k target k₁) :=
      ⟨rests₁, fun known' lives => ⟨seen, from₁, before₁, came, ask' known' lives, fun never => absurd never is⟩⟩
    exact ⟨fun m later => .inl ⟨k₁, le_rfl, later, done⟩, fun _ _ => ⟨k₁, le_rfl, done⟩⟩

end PairRegs

open PairRegs in
theorem paired_expected : PairedExpected Group waves := by
  intro program run c op leader follower n held round goLead goFollow pcLead pcFollow stopLead stopFollow targetLead targetFollow laneLead laneFollow
    apart positive valid leadsAt followsAt wide steps restsLead readyLead restsFollow readyFollow small holds rules past
  have riseAsk : ∀ k, counter (run k) c.ask ≤ counter (run (k + 1)) c.ask := fun k => rules.rises k _ (by simp)
  have riseAnswer : ∀ k, counter (run k) c.answer ≤ counter (run (k + 1)) c.answer := fun k => rules.rises k _ (by simp)
  have lead := (leads apart valid leadsAt wide steps rules.leads restsLead readyLead small holds rules.answer riseAsk).strip positive
  obtain ⟨middle, last, signal, wait, closing⟩ := followsAt
  have sig : ∀ ends, _ := fun ends => signals (ends := ends) apart signal wide steps rules.follows restsFollow readyFollow rules.ask
  have high : middle ≤ stopFollow := by
    obtain ⟨top, aim, branch, offset, size, body, -, -, rfl⟩ := wait
    have := aim.rises
    have := body.rises
    have := closing.rises
    omega
  have follow : Course program follower.1 follower.2 run goFollow stopFollow (fun _ => True)
      (∃ reached, ∀ j, reached ≤ j → 512 * (round + 1) ≤ counter (run j) c.answer)
      fun m => Rests follower.1 follower.2 stopFollow (run m) ∧ Taken c op follower.1 follower.2 run round goFollow targetFollow m :=
    Course.strip positive <| ((sig _).append high fun k after there => (follows apart wait closing steps (Alone.later rules.follows after) there.1
      (readyFollow.keep apart there.2.2 (by simp [PairRegs.vector]) (by simp)) there.2.1).weaken
        (fun m from_ done => ⟨done.1, fun lives => let ⟨seen, low, rest⟩ := done.2 (Lives.part lives le_rfl from_) (Lives.part lives after le_rfl)
          ⟨seen, after.trans low, rest⟩⟩) fun _ _ _ => trivial).weaken (fun _ _ done => done) fun _ _ _ _ => trivial
  -- Whoever sees the answer sees the one of this operation.
  have seen_ : ∀ m, goLead ≤ m → 512 * (round + 1) ≤ counter (run m) c.answer → counter (run m) c.ask ≤ 512 * (round + 1) →
      ∃ t s first, Answer c op run n held round goLead m t s first := fun m later some_ asked => by
    rcases lead.safe m later with ⟨b, -, before, rests, t, s, first, done, -⟩ | ⟨-, early | done⟩
    · have past' : goLead < b := by have := done.low; have := done.order; omega
      have here := done.after b done.order.2 le_rfl
      have all : ∀ j, b ≤ j → j ≤ m → counter (run j) c.answer = 512 * (round + 1) + first := fun j after => by
        induction j, after using Nat.le_induction with
        | base => exact fun _ => here
        | succ j after step =>
          intro upto
          have old := step (by omega)
          exact (rules.held j b past' after rests (by omega) ((rises_from riseAsk (by omega)).trans asked)).trans old
      refine ⟨t, s, first, done.low, ⟨done.order.1, by have := done.order.2; omega⟩, done.small, done.step, done.before, fun j after upto => ?_⟩
      rcases Nat.lt_or_ge b j with late | soon
      · exact all j (Nat.le_of_lt late) upto
      · exact done.after j after soon
    · have := early m later le_rfl
      omega
    · exact done
  have afterLead : ∀ seen, 512 * (round + 1) ≤ counter (run seen) c.answer → goLead ≤ seen := fun seen some_ => by
    by_contra less
    have := rises_from riseAnswer (show seen ≤ goLead by omega)
    have := rules.answer
    omega
  have afterFollow : ∀ t first, PairStep c op run n held round t first → goFollow ≤ t := fun t first step => by
    by_contra less
    have := rises_from riseAsk (show t ≤ goFollow by omega)
    have := step.came
    have := rules.ask
    omega
  have leadPast : ∀ b m t s first, Answer c op run n held round goLead m t s first → (Rests leader.1 leader.2 stopLead (run b) ∧
      ∃ t s first, Answer c op run n held round goLead b t s first ∧ (op = .alloc → (((run b).lds leader.1).read targetLead).toNat = first)) →
      t < b ∧ past leader stopLead targetLead first b := fun b m t s first done there => by
    obtain ⟨rests, t', s', first', done', stored⟩ := there
    obtain ⟨rfl, rfl⟩ := done.unique done'
    exact ⟨by have := done.order; have := done'.order; omega, rests, stored⟩
  have followPast : ∀ b m t s first, Answer c op run n held round goLead m t s first →
      Rests follower.1 follower.2 stopFollow (run b) ∧ Taken c op follower.1 follower.2 run round goFollow targetFollow b → t < b ∧ past follower stopFollow targetFollow first b :=
    fun b m t s first done there => by
      obtain ⟨rests, seen, -, before, some_, asked, stored⟩ := there
      obtain ⟨t', s', first', done'⟩ := seen_ seen (afterLead seen some_) some_ asked
      obtain ⟨rfl, rfl⟩ := done.unique done'
      refine ⟨by have := done.order; have := done'.order; omega, rests, fun is => ?_⟩
      rw [stored is, done'.after seen done'.order.2 le_rfl]
      omega
  have result : ∀ m t s first, Answer c op run n held round goLead m t s first → goLead ≤ t ∧ goFollow ≤ t ∧ PairStep c op run n held round t first :=
    fun m t s first done => ⟨done.low, afterFollow t first done.step, done.step⟩
  refine ⟨?_, fun fair ends => ?_⟩
  · by_cases some_ : ∃ m t s first, Answer c op run n held round goLead m t s first
    · obtain ⟨m, t, s, first, done⟩ := some_
      obtain ⟨low, low', step⟩ := result m t s first done
      exact .inr ⟨t, first, low, low', step, fun k after => (lead.safe k after).imp (fun ⟨b, _, before, there⟩ => ⟨b, before, leadPast b m t s first done there⟩)
        fun inside => inside.1.1, fun k after => (follow.safe k after).imp (fun ⟨b, _, before, there⟩ => ⟨b, before, followPast b m t s first done there⟩)
        fun inside => inside.1.1⟩
    · refine .inl ⟨fun k after => ?_, fun k after => ?_⟩
      · rcases lead.safe k after with ⟨b, -, -, -, t, s, first, done, -⟩ | inside
        · exact absurd ⟨b, t, s, first, done⟩ some_
        · exact inside.1.1
      · rcases follow.safe k after with ⟨b, -, -, -, seen, -, -, came, asked, -⟩ | inside
        · obtain ⟨t, s, first, done⟩ := seen_ seen (afterLead seen came) came asked
          exact absurd ⟨seen, t, s, first, done⟩ some_
        · exact inside.1.1
  · obtain ⟨k, asked⟩ : ∃ k, counter (run k) c.ask = 512 * (round + 1) := by
      obtain ⟨k, after, rests, asked, -⟩ := (sig True).fair fair trivial
      have lives : ∀ m, (∀ j, goFollow ≤ j → j < m → ((run j).wave follower.1 follower.2).pc < middle) →
          Lives (NotYet follower.1 follower.2 run goFollow stopFollow) goFollow m := fun m low q from_ before b after upto rests => by
        have := low b (by omega) (by omega)
        have := rests.pc
        omega
      rcases (sig True).first k after with ⟨m, -, -, there, inside⟩ | inside
      · exact ⟨m, there.2.1 (lives m fun j low' high' => (inside j low' high').1.2.2 positive)⟩
      · have := (inside k after le_rfl).1.2.2 positive
        have := rests.pc
        omega
    obtain ⟨b, after, there⟩ := lead.fair fair ⟨⟨k, fun j later => asked.ge.trans (rises_from riseAsk later)⟩, ends⟩
    obtain ⟨t, s, first, done, -⟩ := id there.2
    have here := done.after b done.order.2 le_rfl
    obtain ⟨b', after', there'⟩ := follow.fair fair ⟨b, fun j later => by have := rises_from riseAnswer later; omega⟩
    obtain ⟨low, low', step⟩ := result b t s first done
    exact ⟨t, first, low, low', step, ⟨b, after, leadPast b b t s first done there⟩, b', after', followPast b' b t s first done there'⟩

end AMDGPU.Lowering.Rows
