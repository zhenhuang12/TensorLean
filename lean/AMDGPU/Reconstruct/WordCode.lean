import AMDGPU.Lowering.Instr.ArriveRow
import AMDGPU.Reconstruct.Course
import AMDGPU.Reconstruct.RemoteCodeSpec

/-! Proofs for code of one lane on words at constant addresses. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {live : Nat → Prop} {own : Space → Nat → Prop} {run : Nat → Machine Group waves} {lane : Fin 64} {ends : Prop}

theorem place_keep {r r' : Regs} {addr : Nat} {vregs sregs : List Nat} (keeps : Keeps r r' vregs sregs) (space : Space) (low : addr ∉ vregs)
    (high : addr + 1 ∉ vregs) : wordPlace space r' addr lane = wordPlace space r addr lane := by
  cases space <;> simp only [wordPlace, keeps.1 _ low, keeps.1 _ high]

/-- What a register holds in the lane. It is a definition of its own since the bound check of an index looks through all equations in the context. -/
def LaneIs (r : Regs) (register : Nat) (lane : Fin 64) (value : Word) : Prop := (r.vgpr register)[lane] = value

theorem LaneIs.keep {r r' : Regs} {register : Nat} {value : Word} {vregs sregs : List Nat} (holds : LaneIs r register lane value)
    (keeps : Keeps r r' vregs sregs) (outside : register ∉ vregs) : LaneIs r' register lane value := (keeps.lane register outside lane).trans holds

namespace WordRegs

variable {c : WordRegs}

def vector (c : WordRegs) : List Nat := [c.addr, c.addr + 1, c.value]

theorem Ready.keep {r r' : Regs} {vregs sregs : List Nat} (apart : c.Apart) (ready : c.Ready r lane) (keeps : Keeps r r' vregs sregs)
    (vector : vregs ⊆ c.vector) (below : ∀ index ∈ sregs, index < execReg) : c.Ready r' lane := by
  refine ⟨fun other => by rw [keeps.sameExec below]; exact ready.one other, ?_⟩
  rw [keeps.1 _ fun member => ?_]
  · exact ready.blank
  · have inside := vector member
    have value := apart.value
    have blank := apart.blank
    simp only [WordRegs.vector, List.mem_cons, List.not_mem_nil, or_false, not_or] at inside value blank
    clear * - inside value blank
    omega

theorem aim_run (space : Space) (place : Nat) (fits : Fits space place) (r : Regs) (single : Single r lane) :
    ∃ r', Run (c.aim space place) r r' ∧ wordPlace space r' c.addr lane = place ∧ Keeps r r' [c.addr, c.addr + 1] [] := by
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := mov_literal c.addr (BitVec.ofNat 32 place) r
  have low := single.writes writes₁
  cases space with
  | lds =>
    refine ⟨r₁, run₁, ?_, keeps₁.mono (by simp) (by simp)⟩
    change ((r₁.vgpr c.addr)[lane]).toNat = place
    rw [low, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  | global =>
    obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := mov_literal (c.addr + 1) (BitVec.ofNat 32 (place / 2 ^ 32)) r₁
    refine ⟨r₂, run₁.append run₂, ?_, keeps₁.append keeps₂⟩
    have small : place < 2 ^ 64 := fits
    have high := (single.keep keeps₁ (by simp)).writes writes₂
    have low₂ : (r₂.vgpr c.addr)[lane] = BitVec.ofNat 32 place := (keeps₂.lane _ (by simp) lane).trans low
    change ((r₂.vgpr (c.addr + 1))[lane] ++ (r₂.vgpr c.addr)[lane]).toNat = place
    rw [high, low₂, BitVec.toNat_append, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := place / 2 ^ 32) (by omega),
      Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by decide)), Nat.mul_comm]
    omega

/-- An address, and an atomic operation on the word there. -/
theorem acts {value : Word} {op : AtomicOp} {dst : Option Nat} {data place pc stop k : Nat} {space : Space} (apart : c.Apart) (fits : Fits space place)
    (placed : PlacedAt program pc (c.aim space place ++ [.atomic op dst (wordAddress space c.addr) data 0, waitAll]) stop)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live own g i run k) (rests : Rests g i pc (run k))
    (ready : c.Ready ((run k).wave g i).regs lane) (holds : LaneIs ((run k).wave g i).regs data lane value) (away : data ∉ [c.addr, c.addr + 1])
    (plain : op ≠ .cmpswap) (clean : Clean run k space place) :
    let Done (m t : Nat) : Prop := k < t ∧ t < m ∧ Stay live own g run k t ∧ Stay live own g run (t + 1) m ∧
      WordStep g space place (op.eval (((run t).memory g space).read place) value 0) (run t) (run (t + 1))
    Course program g i run k stop (fun m => Stay live own g run k m ∨ ∃ t, Done m t) ends fun m => Rests g i stop (run m) ∧
      Keeps ((run k).wave g i).regs ((run m).wave g i).regs ([c.addr, c.addr + 1] ++ dst.toList) [] ∧
      ∃ t, Done m t ∧ ∀ register, dst = some register → LaneIs ((run m).wave g i).regs register lane (((run t).memory g space).read place) := by
  intro Done
  obtain ⟨middle, line, atom⟩ := placed.split
  have low := atom.rises
  obtain ⟨r, run₁, here, keeps⟩ := aim_run (c := c) space place fits ((run k).wave g i).regs ⟨ready.one⟩
  refine Course.append ((Course.line run₁ steps alone line rests rfl).weaken (fun _ _ there => there) fun _ _ kept => .inl kept) low fun k₁ after₁ there => ?_
  obtain ⟨rests₁, regs₁, kept₁⟩ := there
  rw [← regs₁] at here keeps
  have ready₁ := ready.keep apart keeps (by simp [WordRegs.vector]) (by simp)
  have value' : (((run k₁).wave g i).regs.vgpr data)[lane] = value := holds.keep keeps away
  have none_ : AtomicOp.compared op ((run k₁).wave g i).regs 0 lane = 0 := ite_eq_right plain
  have all : ∀ m t, Took live own g run k₁ m t (Lands g i space place lane op dst (((run k₁).wave g i).regs.vgpr data)[lane]
      (AtomicOp.compared op ((run k₁).wave g i).regs 0 lane) ((run k₁).wave g i).regs) → Done m t := fun m t took => by
    have step := took.lands.step
    rw [value', none_] at step
    exact ⟨by have := took.after; omega, took.before, kept₁.trans took.first, took.last, step⟩
  refine (Course.atom (op := op) (dst := dst) (data := data) (compare := 0) steps (alone.later after₁) atom rests₁ ready₁.one here (clean.later after₁)).weaken
    (fun m after₂ there => ?_) fun m _ there => there.elim (fun kept => .inl (kept₁.trans kept)) fun ⟨t, took⟩ => .inr ⟨t, all m t took⟩
  obtain ⟨rests₂, t, took, regs₂⟩ := there
  have keeps₂ := took.lands.keeps
  rw [← regs₂] at keeps₂
  exact ⟨rests₂, (keeps.append keeps₂).mono (by simp) (by simp), t, all m t took, fun register same => by unfold LaneIs; rw [regs₂]; exact took.lands.old register same⟩

/-- The value is what the word had at step `t`. -/
theorem loads {place pc stop k : Nat} {space : Space} (apart : c.Apart) (fits : Fits space place) (placed : PlacedAt program pc (c.load space place) stop)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live own g i run k) (rests : Rests g i pc (run k))
    (ready : c.Ready ((run k).wave g i).regs lane) (clean : Clean run k space place) :
    Course program g i run k stop (fun m => Stay live own g run k m) ends fun m => Rests g i stop (run m) ∧
      Keeps ((run k).wave g i).regs ((run m).wave g i).regs c.vector [] ∧ Stay live own g run k m ∧
      ∃ t, k < t ∧ t < m ∧ Stay live own g run k t ∧ LaneIs ((run m).wave g i).regs c.value lane (((run t).memory g space).read place) := by
  have all : ∀ m t, k < t ∧ t < m ∧ Stay live own g run k t ∧ Stay live own g run (t + 1) m ∧
      WordStep g space place (AtomicOp.add.eval (((run t).memory g space).read place) 0 0) (run t) (run (t + 1)) →
      Stay live own g run k m := fun m t ⟨_, _, first, last, step⟩ => by
    rw [show AtomicOp.add.eval (((run t).memory g space).read place) 0 0 = ((run t).memory g space).read place from BitVec.add_zero _] at step
    exact (first.next fun _ => step.quiet).trans last
  refine (acts (op := .add) (dst := some c.value) (data := c.blank) apart fits placed steps alone rests ready ready.blank apart.blank (by decide) clean).weaken
    (fun m _ there => ?_) fun m _ there => there.elim id fun ⟨t, done⟩ => all m t done
  obtain ⟨rests', keeps, t, done, value⟩ := there
  exact ⟨rests', keeps, all m t done, t, done.1, done.2.1, done.2.2.1, value _ rfl⟩

/-- The bytes of `own` outside of a word. -/
def Except' (own : Space → Nat → Prop) (space : Space) (place : Nat) (space' : Space) (byte : Nat) : Prop :=
  own space' byte ∧ ¬WordAt space place space' byte

theorem WordStep.except {space : Space} {place : Nat} {word : Word} {before after : Machine Group waves} (step : WordStep g space place word before after) :
    OwnSame (Except' own space place) g before after :=
  step.same fun byte inside => by
    have := inside.2
    simp only [WordAt, true_and, not_and, not_lt] at this
    omega

/-- The word has the value of the register, and the other bytes of `own` stay. -/
theorem stores {value : Word} {place register pc stop k : Nat} {space : Space} (apart : c.Apart) (fits : Fits space place)
    (placed : PlacedAt program pc (c.store space place register) stop) (steps : ∀ k, (run k).Step program (run (k + 1)))
    (alone : Alone live own g i run k) (rests : Rests g i pc (run k)) (ready : c.Ready ((run k).wave g i).regs lane)
    (holds : LaneIs ((run k).wave g i).regs register lane value) (away : register ∉ [c.addr, c.addr + 1]) (owns : Owns own space place)
    (clean : Clean run k space place) :
    Course program g i run k stop (fun m => Stay live (Except' own space place) g run k m) ends fun m => Rests g i stop (run m) ∧
      Keeps ((run k).wave g i).regs ((run m).wave g i).regs [c.addr, c.addr + 1] [] ∧ Stay live (Except' own space place) g run k m ∧
      (Lives live k m → ((run m).memory g space).read place = value) := by
  have all : ∀ m t, k < t ∧ t < m ∧ Stay live own g run k t ∧ Stay live own g run (t + 1) m ∧
      WordStep g space place (AtomicOp.swap.eval (((run t).memory g space).read place) value 0) (run t) (run (t + 1)) →
      Stay live (Except' own space place) g run k m := fun m t ⟨_, _, first, last, step⟩ =>
    ((first.fewer fun _ _ inside => inside.1).next fun _ => WordStep.except step).trans (last.fewer fun _ _ inside => inside.1)
  refine (acts (op := .swap) (dst := none) (data := register) apart fits placed steps alone rests ready holds away (by decide) clean).weaken
    (fun m _ there => ?_) fun m _ there => there.elim (fun kept => kept.fewer fun _ _ inside => inside.1) fun ⟨t, done⟩ => all m t done
  obtain ⟨rests', keeps, t, done, -⟩ := there
  refine ⟨rests', keeps.mono (by simp) (by simp), all m t done, fun lives => ?_⟩
  obtain ⟨before, after, -, last, step⟩ := done
  exact (last.read owns last.le le_rfl (lives.part (by omega) le_rfl)).trans step.place.1

/-- The bytes of `own` outside of a run of words. -/
def Outside (own : Space → Nat → Prop) (space : Space) (place words : Nat) (space' : Space) (byte : Nat) : Prop :=
  own space' byte ∧ ¬Words space place words space' byte

/-- The words of the source get to the destination. `source` is what they have whenever the code reads them. -/
theorem copies {from' to' : Space × Nat} {words k pc : Nat} {source : Nat → Word} {known : Prop} (apart : c.Apart)
    (fits : ∀ w < words, Fits from'.1 (from'.2 + 4 * w)) (fits' : ∀ w < words, Fits to'.1 (to'.2 + 4 * w))
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live own g i run k) (rests : Rests g i pc (run k))
    (ready : c.Ready ((run k).wave g i).regs lane) (owns : ∀ w < words, Owns own to'.1 (to'.2 + 4 * w))
    (clean : ∀ w < words, Clean run k from'.1 (from'.2 + 4 * w) ∧ Clean run k to'.1 (to'.2 + 4 * w))
    (reads : known → ∀ j, k ≤ j → Stay live (Outside own to'.1 to'.2 words) g run k j → Lives live k j → ∀ w < words,
      ((run j).memory g from'.1).read (from'.2 + 4 * w) = source w) :
    ∀ n ≤ words, ∀ stop, PlacedAt program pc (c.copy from' to' n) stop →
      Course program g i run k stop (fun m => Stay live (Outside own to'.1 to'.2 words) g run k m) ends fun m => Rests g i stop (run m) ∧
        Keeps ((run k).wave g i).regs ((run m).wave g i).regs c.vector [] ∧ Stay live (Outside own to'.1 to'.2 words) g run k m ∧
        (known → Lives live k m → ∀ w < n, ((run m).memory g to'.1).read (to'.2 + 4 * w) = source w) := by
  intro n
  induction n with
  | zero =>
    intro _ stop placed
    cases placed
    have done : Rests g i pc (run k) ∧ Keeps ((run k).wave g i).regs ((run k).wave g i).regs c.vector [] ∧
        Stay live (Outside own to'.1 to'.2 words) g run k k ∧
        (known → Lives live k k → ∀ w < 0, ((run k).memory g to'.1).read (to'.2 + 4 * w) = source w) :=
      ⟨rests, (Keeps.refl _).mono (by simp) (by simp), .self _, fun _ _ w never => by omega⟩
    exact ⟨fun m later => .inl ⟨k, le_rfl, later, done⟩, fun _ _ => ⟨k, le_rfl, done⟩⟩
  | succ n ih =>
    intro few stop placed
    unfold WordRegs.copy at placed
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton] at placed
    obtain ⟨middle, first, placed⟩ := placed.split
    obtain ⟨middle', load, store⟩ := placed.split
    have low := load.rises
    have low' := store.rises
    have inWord : ∀ space byte, Outside own to'.1 to'.2 words space byte → Except' own to'.1 (to'.2 + 4 * n) space byte := fun space byte inside =>
      ⟨inside.1, fun word => inside.2 ⟨word.1, by have := word.2.1; omega, by have := word.2.2; omega⟩⟩
    refine Course.append (ih (by omega) middle first) (by omega) fun k₁ after₁ there => ?_
    obtain ⟨rests₁, keeps₁, kept₁, done₁⟩ := there
    have ready₁ := ready.keep apart keeps₁ (List.Subset.refl _) (by simp)
    refine Course.append ((loads apart (fits n (by omega)) load steps (alone.later after₁) rests₁ ready₁
      ((clean n (by omega)).1.later after₁)).weaken (fun _ _ there => there)
      fun _ _ kept => kept₁.trans (kept.fewer fun _ _ inside => inside.1)) (by omega) fun k₂ after₂ there => ?_
    obtain ⟨rests₂, keeps₂, kept₂, t, from_, before, until_, value⟩ := there
    have ready₂ := ready₁.keep apart keeps₂ (List.Subset.refl _) (by simp)
    have kept₂' := kept₁.trans (kept₂.fewer fun _ _ inside => inside.1)
    refine (stores apart (fits' n (by omega)) store steps (alone.later (by omega)) rests₂ ready₂ value (by have := apart.value; simp at this ⊢; tauto)
      (owns n (by omega)) ((clean n (by omega)).2.later (by omega))).weaken (fun m after₃ there => ?_) fun _ _ kept => kept₂'.trans (kept.fewer inWord)
    obtain ⟨rests₃, keeps₃, kept₃, stored⟩ := there
    refine ⟨rests₃, ((keeps₁.append keeps₂).append keeps₃).mono (by simp [WordRegs.vector]) (by simp), kept₂'.trans (kept₃.fewer inWord), fun is lives w small => ?_⟩
    rcases Nat.lt_or_ge w n with old | new
    · have here := done₁ is (lives.part le_rfl (by omega)) w old
      have same := kept₂.read (owns w (by omega)) kept₂.le le_rfl (lives.part after₁ (by omega))
      have same' := kept₃.read (space := to'.1) (place := to'.2 + 4 * w) (fun x less => ⟨owns w (by omega) x less, fun word => by
        have := word.2.1
        omega⟩) kept₃.le le_rfl (lives.part (by omega) le_rfl)
      exact same'.trans (same.trans here)
    · cases (by omega : w = n)
      rw [stored (lives.part (by omega) le_rfl)]
      exact reads is t (by omega) (kept₁.trans (until_.fewer fun _ _ inside => inside.1)) (lives.part le_rfl (by omega)) n (by omega)

theorem _root_.AMDGPU.Lowering.Rows.Totals.up {place : Nat} {total : Nat → Nat} (totals : Totals run place total) {a b : Nat} (before : a ≤ b) :
    total a ≤ total b := by
  induction b, before using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ step => exact step.trans (totals.rises b)

/-- As long as the word stays, so does its total. -/
theorem _root_.AMDGPU.Lowering.Rows.Totals.still {place : Nat} {total : Nat → Nat} (totals : Totals run place total) {a b : Nat} (before : a ≤ b)
    (same : ∀ j, a ≤ j → j ≤ b → counter (run j) place = counter (run a) place) : total b = total a := by
  induction b, before using Nat.le_induction with
  | base => rfl
  | succ b after step =>
    have old := step fun j low high => same j low (by omega)
    have word := totals.word (b + 1)
    have word' := totals.word b
    have := totals.rises b
    have := totals.slow b
    rw [same (b + 1) (by omega) le_rfl] at word
    rw [same b after (by omega)] at word'
    omega

/-- The sign of the difference of two words compares their totals. -/
theorem behind_iff {v w : Word} {a b : Nat} (word : v.toNat = a % 2 ^ 32) (word' : w.toNat = b % 2 ^ 32) (near : NearCount a b) :
    (v - w).slt 0#32 = true ↔ a < b := by
  obtain ⟨above, below⟩ := near
  rw [BitVec.slt_zero_eq_msb, BitVec.msb_eq_decide, BitVec.toNat_sub, word, word', decide_eq_true_eq]
  omega

/-- The wait. The word that ended it was seen at step `seen`, and the register `t` has how far it was past `want`. -/
theorem waits {place pc stop k limit : Nat} {total : Nat → Nat} (apart : c.Apart) (fits : Fits .global place) (placed : c.Waits program place pc stop)
    (steps : ∀ k, (run k).Step program (run (k + 1))) (alone : Alone live own g i run k) (rests : Rests g i pc (run k))
    (ready : c.Ready ((run k).wave g i).regs lane) (want : (((run k).wave g i).regs.sgpr c.want).toNat = limit % 2 ^ 32)
    (totals : Totals run place total) (near : ∀ j, k ≤ j → live j → NearCount (total j) limit) :
    Course program g i run k stop (fun m => Stay live own g run k m) (∃ reached, ∀ j, reached ≤ j → limit ≤ total j ∧ NearCount (total j) limit) fun m =>
      Rests g i stop (run m) ∧ Stay live own g run k m ∧ Keeps ((run k).wave g i).regs ((run m).wave g i).regs c.vector [c.t] ∧
      ∃ seen, k ≤ seen ∧ seen < m ∧ (Lives live k m → limit ≤ total seen) ∧
        ((run m).wave g i).regs.sgpr c.t = (run seen).global.read place - ((run k).wave g i).regs.sgpr c.want := by
  obtain ⟨top, aim, branch, offset, size, body, fetch, back, rfl⟩ := placed
  have low := body.rises
  have below : ∀ index ∈ [c.t], index < execReg := by simpa using apart.below
  obtain ⟨r₁, line, here, keeps₁⟩ := aim_run (c := c) .global place fits ((run k).wave g i).regs ⟨ready.one⟩
  have value' := apart.value
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at value'
  let late (j : Nat) : Prop := ∀ j', j ≤ j' → limit ≤ total j' ∧ NearCount (total j') limit
  let state (j : Nat) : Prop := Rests g i top (run j) ∧ Stay live own g run k j ∧ wordPlace .global ((run j).wave g i).regs c.addr lane = place ∧
    Keeps ((run k).wave g i).regs ((run j).wave g i).regs c.vector [c.t]
  refine Course.append ((Course.line line steps alone aim rests rfl).weaken (fun _ _ there => there) fun _ _ kept => kept)
    (by omega) fun k₁ after₁ there => ?_
  obtain ⟨rests₁, regs₁, kept₁⟩ := there
  rw [← regs₁] at here keeps₁
  refine (Course.loop (late := late) (state := state) (fun j after there => ?_) ⟨rests₁, kept₁, here, keeps₁.mono (by simp [WordRegs.vector]) (by simp)⟩).weaken
    (fun _ _ there => there) (fun _ _ kept => kept) fun ⟨reached, all⟩ => ⟨reached, fun j from_ j' later => all j' (from_.trans later)⟩
  obtain ⟨rests₂, kept₂, here₂, keeps₂⟩ := there
  have ready₂ := ready.keep apart keeps₂ (List.Subset.refl _) below
  obtain ⟨middle, atom, compare⟩ := body.split
  have low' := compare.rises
  have still : ∀ m t, Took live own g run j m t (Lands g i .global place lane .add (some c.value) (((run j).wave g i).regs.vgpr c.blank)[lane]
      (AtomicOp.compared .add ((run j).wave g i).regs 0 lane) ((run j).wave g i).regs) → Stay live own g run j m := fun m t took => by
    have step := took.lands.step
    rw [ready₂.blank, show AtomicOp.add.eval (((run t).memory g .global).read place) 0 _ = ((run t).memory g .global).read place from BitVec.add_zero _] at step
    exact (took.first.next fun _ => step.quiet).trans took.last
  refine Course.append ((Course.atom (space := .global) (data := c.blank) (compare := 0) (op := .add) (dst := some c.value) steps
    (alone.later (by omega)) atom rests₂ ready₂.one here₂ fun _ n _ b small => totals.settled n b small).weaken (fun _ _ there => there) fun m _ there => kept₂.trans (there.elim id fun ⟨t, took⟩ => still m t took))
    (by omega) fun k₃ after₃ there => ?_
  obtain ⟨rests₃, seen, took, regs₃⟩ := there
  have from_ := took.after
  have before := took.before
  have kept₃ := still k₃ seen took
  have keeps₃ := took.lands.keeps
  have value := took.lands.old _ rfl
  rw [← regs₃] at keeps₃ value
  have all₃ := (keeps₂.append keeps₃).mono (v' := c.vector) (s' := [c.t]) (by clear * -; intro x; simp [WordRegs.vector]) (by simp)
  have ready₃ := ready.keep apart all₃ (List.Subset.refl _) below
  have here₃ : wordPlace .global ((run k₃).wave g i).regs c.addr lane = place :=
    (place_keep keeps₃ .global (by simpa using Ne.symm value'.2.1) (by simpa using Ne.symm value'.2.2)).trans here₂
  obtain ⟨r₄, run₄, value₄, keeps₄⟩ := lane_step c.t c.value ((run k₃).wave g i).regs lane ready₃.one
  obtain ⟨r₄', run₄', value₄', keeps₄'⟩ := scalar_step .subU32 c.t (.reg c.t) (.reg c.want) r₄
  obtain ⟨r₅, run₅, flag, keeps₅⟩ := scalar_compare .ltI32 (.reg c.t) (.lit 0) r₄'
  have kept₃ := kept₂.trans kept₃
  refine Course.append ((Course.line ((run₄.append run₄').append run₅) steps (alone.later (by omega)) compare rests₃ rfl).weaken (fun _ _ there => there)
    fun _ _ kept => kept₃.trans kept) (by omega) fun k₅ after₅ there => ?_
  obtain ⟨rests₅, regs₅, kept₅⟩ := there
  have kept₅ := kept₃.trans kept₅
  refine (Course.branch steps (alone.later (by omega)) fetch rests₅).weaken (fun m after₆ there => ?_) fun _ _ kept => kept₅.trans kept
  obtain ⟨later, rests₆, regs₆, kept₆⟩ := there
  have kept₆ := kept₅.trans kept₆
  have want₄ : r₄.sgpr c.want = ((run k).wave g i).regs.sgpr c.want := by
    rw [keeps₄.2 _ (by simpa using apart.want), all₃.2 _ (by simpa using apart.want)]
  have t₄ : r₄'.sgpr c.t = (run seen).global.read place - ((run k).wave g i).regs.sgpr c.want := by
    rw [value₄']
    change r₄.sgpr c.t - r₄.sgpr c.want = _
    rw [want₄, value₄, value]
    rfl
  have t₅ : ((run m).wave g i).regs.sgpr c.t = (run seen).global.read place - ((run k).wave g i).regs.sgpr c.want := by
    rw [regs₆, regs₅, keeps₅.2 _ (by simp), t₄]
  have all₅ := (all₃.append ((keeps₄.append keeps₄').append keeps₅)).mono (v' := c.vector) (s' := [c.t]) (by clear * -; intro x; simp) (by clear * -; intro x; simp)
  rw [← regs₅, ← regs₆] at all₅
  have flag' : NearCount (total seen) limit → (((run k₅).wave g i).regs.scc = true ↔ total seen < limit) := fun close => by
    rw [regs₅, flag]
    change BitVec.slt (r₄'.sgpr c.t) 0#32 = true ↔ _
    rw [t₄]
    exact behind_iff (totals.word seen) want close
  refine ⟨by omega, ?_⟩
  cases scc : ((run k₅).wave g i).regs.scc with
  | false =>
    rw [scc] at rests₆ flag'
    refine .inl ⟨rests₆, kept₆, all₅, seen, by omega, by omega, fun lives => ?_, t₅⟩
    exact Nat.not_lt.mp fun less => absurd ((flag' (near seen (by omega) (lives seen (by omega) (by omega)))).mpr less) (by decide)
  | true =>
    rw [scc] at rests₆
    refine .inr ⟨⟨by rw [← back]; exact rests₆, kept₆, ?_, all₅⟩, fun late' => ?_⟩
    · rw [regs₆, regs₅]
      exact (place_keep ((keeps₄.append keeps₄').append keeps₅) .global (by simp) (by simp)).trans here₃
    · obtain ⟨enough, close⟩ := late' seen (by omega)
      have := (flag' close).mp scc
      omega

end WordRegs

end AMDGPU.Lowering.Rows
