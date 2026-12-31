import AMDGPU.Lowering.Instr.BulkSpec
import AMDGPU.Lowering.Instr.Groups

/-! Proof for `st.bulk`. -/

namespace AMDGPU.Lowering.Rows

open Instr (wellSpaced maxStates)

/-- A mask and its condition code. -/
theorem and_lanes (r : Regs) (dst a b : Nat) :
    ∃ r', Run [.sand64 dst (.reg a) (.reg b)] r r' ∧ (∀ lane, r'.mask dst lane = (r.mask a lane && r.mask b lane)) ∧
      (r'.scc = true ↔ ∃ lane : Fin 64, (r.mask a lane && r.mask b lane) = true) ∧ Keeps r r' [] [dst, dst + 1] := by
  obtain ⟨r', run, value, flag, keeps⟩ := and_step r dst (.reg a) (.reg b)
  refine ⟨r', run, fun lane => ?_, ?_, keeps⟩
  · rw [Regs.mask, value, BitVec.getLsbD_and]
    rfl
  · rw [flag, bne_iff_ne]
    refine (and_ne_zero_iff _ _).trans (exists_congr fun lane => ?_)
    rw [Bool.and_eq_true]
    exact and_comm

/-- Two words from an address for each active lane. -/
def pairWords (active : Fin 64 → Bool) (address : Fin 64 → Nat) (low high : Fin 64 → Word) : List (Nat × Word) :=
  (List.finRange 64).flatMap fun lane =>
    if active lane then [(address lane, low lane), (address lane + 4, high lane)] else []

theorem pairWords_mem (active : Fin 64 → Bool) (address : Fin 64 → Nat) (low high : Fin 64 → Word)
    (zeros : ∀ lane, active lane = true → low lane = 0 ∧ high lane = 0) (entry : Nat × Word) :
    entry ∈ pairWords active address low high ↔ entry.2 = 0 ∧ ∃ lane : Fin 64, active lane = true ∧
      (entry.1 = address lane ∨ entry.1 = address lane + 4) := by
  simp only [pairWords, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨lane, member⟩
    cases on : active lane with
    | false => simp [on] at member
    | true =>
      obtain ⟨first, second⟩ := zeros lane on
      simp only [on, ite_true, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl
      · exact ⟨first, lane, on, .inl rfl⟩
      · exact ⟨second, lane, on, .inr rfl⟩
  · rintro ⟨value, lane, on, place⟩
    obtain ⟨first, second⟩ := zeros lane on
    refine ⟨lane, ?_⟩
    simp only [on, ite_true, List.mem_cons, List.not_mem_nil, or_false]
    rcases place with place | place
    · exact .inl (Prod.ext place (value.trans first.symm))
    · exact .inr (Prod.ext place (value.trans second.symm))

/-- The words that one turn stores. -/
def bulkWords (r : Regs) (v : Nat) : List (Nat × Word) :=
  pairWords (fun lane => r.exec[lane]) (fun lane => (r.vgpr v)[lane].toNat + 0) (fun lane => (r.vgpr (v + 2))[lane])
    fun lane => (r.vgpr (v + 2 + 1))[lane]

/-- Zeros at the 8 bytes of each active lane. -/
theorem bulkWords_mem (r : Regs) (v : Nat)
    (zeros : ∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr (v + 2))[lane] = 0 ∧ (r.vgpr (v + 3))[lane] = 0)
    (entry : Nat × Word) : entry ∈ bulkWords r v ↔ entry.2 = 0 ∧ ∃ lane : Fin 64, r.exec[lane] = true ∧
      (entry.1 = (r.vgpr v)[lane].toNat ∨ entry.1 = (r.vgpr v)[lane].toNat + 4) :=
  pairWords_mem _ _ _ _ zeros entry

/-- `v_cmp_ne_u32` with 0. -/
theorem compare_zero (r : Regs) (dst index : Nat) :
    ∃ r', Run [.vcmp (.u32 .ne) dst (.vgpr index) (.scalar (.lit 0))] r r' ∧
      (∀ lane : Fin 64, r'.mask dst lane = (r.exec[lane] && decide ((r.vgpr index)[lane].toNat ≠ 0))) ∧
      Keeps r r' [] [dst, dst + 1] := by
  obtain ⟨r', run, lanes, keeps⟩ := compare_lanes (.u32 .ne) r dst (.vgpr index) (.scalar (.lit 0))
  have differ : ∀ x : Word, (VCmp.u32 .ne).eval x 0 = decide (x.toNat ≠ 0) := fun x =>
    (Ops.compare_expected x 0).2.2.2.2.2.2.2.2.2.2.1
  refine ⟨r', run, fun lane => ?_, keeps⟩
  rw [lanes, vsrc_vgpr, ← differ]
  rfl

theorem forall₂_last {α β : Type} (relation : α → β → Prop) (xs : List β) (y : β) :
    ∀ list : List α, List.Forall₂ relation list (xs ++ [y]) →
      ∃ before last, list = before ++ [last] ∧ List.Forall₂ relation before xs ∧ relation last y := by
  induction xs with
  | nil =>
    intro list match_
    cases match_ with
    | cons here rest =>
      cases rest
      exact ⟨[], _, rfl, .nil, here⟩
  | cons x xs step =>
    intro list match_
    cases match_ with
    | cons here rest =>
      obtain ⟨before, last, rfl, earlier, final⟩ := step _ rest
      exact ⟨_ :: before, last, rfl, .cons here earlier, final⟩

theorem zero_byte (k : Nat) : wordByte 0 k = 0 := by simp [wordByte]

/-- Writing zeros. -/
theorem writes_zeros (list : List (Nat × Word)) (zeros : ∀ entry ∈ list, entry.2 = 0) (memory : Memory) (byte : Nat) :
    ((∃ entry ∈ list, entry.1 ≤ byte ∧ byte < entry.1 + 4) → memory.writes list byte = 0) ∧
      ((∀ entry ∈ list, ¬(entry.1 ≤ byte ∧ byte < entry.1 + 4)) → memory.writes list byte = memory byte) := by
  induction list generalizing memory with
  | nil => exact ⟨fun ⟨_, member, _⟩ => absurd member List.not_mem_nil, fun _ => rfl⟩
  | cons first list step =>
    have later := step (fun entry member => zeros entry (List.mem_cons_of_mem _ member)) (memory.write first.1 first.2)
    have first₀ := zeros first List.mem_cons_self
    refine ⟨fun covered => ?_, fun away => ?_⟩
    · by_cases again : ∃ entry ∈ list, entry.1 ≤ byte ∧ byte < entry.1 + 4
      · exact later.1 again
      · obtain ⟨entry, member, covers⟩ := covered
        have same : entry = first := by
          rcases List.mem_cons.mp member with same | inside
          · exact same
          · exact absurd ⟨entry, inside, covers⟩ again
        subst same
        refine (later.2 fun other inside covers' => again ⟨other, inside, covers'⟩).trans ?_
        rw [Memory.write, ite_eq_left covers, first₀, zero_byte]
    · refine (later.2 fun entry member => away entry (List.mem_cons_of_mem _ member)).trans ?_
      rw [Memory.write, ite_eq_right (away first List.mem_cons_self)]

/-- Operations that store zeros, by the bytes that they cover. -/
def Zeroes (ops : List Pending) (covered : Nat → Prop) : Prop :=
  (∀ op ∈ ops, ∃ words, op = .store .lds words 2) ∧
  ∀ (memory : Memory) (orders : List (List (Nat × Word))),
    List.Forall₂ (fun order op => order.Perm (Pending.written .lds op)) orders ops →
    ∀ byte, (covered byte → landAll memory orders byte = 0) ∧ (¬covered byte → landAll memory orders byte = memory byte)

theorem Zeroes.none : Zeroes [] fun _ => False := by
  refine ⟨fun _ member => absurd member List.not_mem_nil, fun memory orders match_ byte => ?_⟩
  cases match_
  exact ⟨False.elim, fun _ => rfl⟩

theorem Zeroes.push {ops : List Pending} {covered covered' : Nat → Prop} (zeroes : Zeroes ops covered)
    (words : List (Nat × Word)) (zeros : ∀ entry ∈ words, entry.2 = 0)
    (cover : ∀ byte, covered' byte ↔ covered byte ∨ ∃ entry ∈ words, entry.1 ≤ byte ∧ byte < entry.1 + 4) :
    Zeroes (ops ++ [.store .lds words 2]) covered' := by
  refine ⟨fun op member => ?_, fun memory orders match_ byte => ?_⟩
  · rcases List.mem_append.mp member with before | last
    · exact zeroes.1 op before
    · exact ⟨words, List.mem_singleton.mp last⟩
  obtain ⟨before, order, rfl, match₁, perm⟩ := forall₂_last _ _ _ _ match_
  have same : order.Perm words := perm
  have lands := writes_zeros order (fun entry member => zeros entry (same.mem_iff.mp member))
    (landAll memory before) byte
  have earlier := zeroes.2 memory before match₁ byte
  have split : landAll memory (before ++ [order]) = (landAll memory before).writes order := by
    simp [landAll]
  rw [split, cover]
  have again : (∃ entry ∈ order, entry.1 ≤ byte ∧ byte < entry.1 + 4) ↔
      ∃ entry ∈ words, entry.1 ≤ byte ∧ byte < entry.1 + 4 :=
    exists_congr fun entry => and_congr_left fun _ => same.mem_iff
  refine ⟨fun covers => ?_, fun away => ?_⟩
  · by_cases here : ∃ entry ∈ order, entry.1 ≤ byte ∧ byte < entry.1 + 4
    · exact lands.1 here
    · rw [lands.2 fun entry member inside => here ⟨entry, member, inside⟩]
      exact earlier.1 (covers.resolve_right fun there => here (again.mpr there))
  · rw [not_or] at away
    rw [lands.2 fun entry member inside => away.2 (again.mp ⟨entry, member, inside⟩)]
    exact earlier.2 away.1

/-! ### The loop -/

section Loop

variable (v s : Nat) (r₀ : Regs) (from' count : Fin 64 → Nat)

/-- After `t` turns. -/
structure Bulk (t : Nat) (r : Regs) : Prop where
  exec : ∀ lane : Fin 64, r.exec[lane] = (r₀.exec[lane] && decide (8 * t < count lane))
  addr : ∀ lane : Fin 64, r₀.exec[lane] = true → 8 * t ≤ count lane → (r.vgpr v)[lane].toNat = from' lane + 8 * t
  left : ∀ lane : Fin 64, r₀.exec[lane] = true → 8 * t ≤ count lane →
    (r.vgpr (v + 1))[lane].toNat = count lane - 8 * t
  zeros : ∀ lane : Fin 64, r₀.exec[lane] = true → (r.vgpr (v + 2))[lane] = 0 ∧ (r.vgpr (v + 3))[lane] = 0
  saved : ∀ lane : Fin 64, r.mask s lane = r₀.exec[lane]
  keeps : Keeps r₀ r ((List.range 4).map (v + ·)) ((List.range 4).map (s + ·) ++ [execReg, execReg + 1])

/-- The bytes stored in `t` turns. -/
def stored (t byte : Nat) : Prop :=
  ∃ lane : Fin 64, r₀.exec[lane] = true ∧ from' lane ≤ byte ∧ byte < from' lane + min (8 * t) (count lane)

variable {v s r₀ from' count}

/-- The registers of a turn. -/
theorem bulk_step (free : s + 4 ≤ execReg)
    (fits : ∀ lane : Fin 64, r₀.exec[lane] = true → count lane % 8 = 0 ∧ from' lane + count lane < 2 ^ 32)
    {t : Nat} {r : Regs} (bulk : Bulk v s r₀ from' count t r) :
    ∃ r', Run (bulkTurn v s).tail r r' ∧ Bulk v s r₀ from' count (t + 1) r' ∧
      (r'.scc = true ↔ ∃ lane : Fin 64, r'.exec[lane] = true) := by
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r) (instr := .vop2 .addU32 v (.scalar (.lit 8)) (.vgpr v))
    (value := fun lane => 8 + (r.vgpr v)[lane]) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .vop2 .addU32 (v + 1) (.scalar (.lit (-8))) (.vgpr (v + 1)))
    (value := fun lane => -8 + (r₁.vgpr (v + 1))[lane]) fun _ => rfl
  obtain ⟨r₃, run₃, differ, keeps₃⟩ := compare_zero r₂ (s + 2) (v + 1)
  obtain ⟨r₄, run₄, both, flag, keeps₄⟩ := and_lanes r₃ execReg execReg (s + 2)
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₂
  have vector : ∀ index, r₄.vgpr index = r₂.vgpr index := fun index =>
    (keeps₄.1 index (by simp)).trans (keeps₃.1 index (by simp))
  have active : ∀ lane : Fin 64, r.exec[lane] = true → r₀.exec[lane] = true ∧ 8 * t < count lane := fun lane on => by
    rw [bulk.exec, Bool.and_eq_true, decide_eq_true_eq] at on
    exact on
  have address : ∀ lane : Fin 64, r.exec[lane] = true → (r₄.vgpr v)[lane].toNat = from' lane + 8 * (t + 1) := by
    intro lane on
    obtain ⟨on₀, more⟩ := active lane on
    have old := bulk.addr lane on₀ (by omega)
    have small := fits lane on₀
    rw [vector, keeps₂.1 v (by simp), writes₁.active lane on, BitVec.toNat_add, old]
    change (8 + _) % 2 ^ 32 = _
    omega
  have bytes : ∀ lane : Fin 64, r.exec[lane] = true → (r₂.vgpr (v + 1))[lane].toNat = count lane - 8 * (t + 1) := by
    intro lane on
    obtain ⟨on₀, more⟩ := active lane on
    have old := bulk.left lane on₀ (by omega)
    have small := fits lane on₀
    rw [writes₂.active lane (by rw [e₁]; exact on), keeps₁.1 (v + 1) (by simp), BitVec.toNat_add, old]
    change (4294967288 + _) % 2 ^ 32 = _
    omega
  have idle : ∀ lane : Fin 64, r.exec[lane] = false → ∀ index, (r₄.vgpr index)[lane] = (r.vgpr index)[lane] := by
    intro lane off index
    rw [vector, writes₂.inactive keeps₂ lane (by rw [e₁]; exact off), writes₁.inactive keeps₁ lane off]
  have exec : ∀ lane : Fin 64, r₄.exec[lane] = (r₀.exec[lane] && decide (8 * (t + 1) < count lane)) := by
    intro lane
    rw [exec_mask, both, ← exec_mask, differ, e₃, e₂]
    cases on : r.exec[lane] with
    | false =>
      have old := bulk.exec lane
      rw [on] at old
      rw [Bool.false_and]
      cases on₀ : r₀.exec[lane] with
      | false => rfl
      | true =>
        rw [on₀, Bool.true_and] at old
        have done : ¬8 * t < count lane := of_decide_eq_false old.symm
        rw [decide_eq_false (by omega : ¬8 * (t + 1) < count lane)]
        rfl
    | true =>
      obtain ⟨on₀, more⟩ := active lane on
      have size := fits lane on₀
      rw [Bool.true_and, Bool.true_and, on₀, Bool.true_and, bytes lane on]
      exact decide_eq_decide.mpr (by omega)
  refine ⟨r₄, ((run₁.append run₂).append run₃).append run₄, ⟨exec, fun lane on₀ most => ?_, fun lane on₀ most => ?_,
    fun lane on₀ => ?_, fun lane => ?_, ?_⟩, ?_⟩
  · exact address lane (by rw [bulk.exec, on₀, Bool.true_and, decide_eq_true_eq]; omega)
  · rw [vector]
    exact bytes lane (by rw [bulk.exec, on₀, Bool.true_and, decide_eq_true_eq]; omega)
  · rw [vector, vector, keeps₂.1 (v + 2) (by simp), keeps₂.1 (v + 3) (by simp), keeps₁.1 (v + 2) (by simp),
      keeps₁.1 (v + 3) (by simp)]
    exact bulk.zeros lane on₀
  · rw [← bulk.saved]
    refine (((keeps₁.append keeps₂).append keeps₃).append keeps₄).sameMask s ?_ ?_ lane <;>
      simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] <;> omega
  · refine (bulk.keeps.append (((keeps₁.append keeps₂).append keeps₃).append keeps₄)).mono ?_ ?_
    · intro index member
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
      rcases member with old | (rfl | rfl)
      · exact old
      · exact ⟨0, by omega, rfl⟩
      · exact ⟨1, by omega, rfl⟩
    · intro index member
      simp only [List.nil_append, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
        or_false] at member ⊢
      rcases member with old | ((rfl | rfl) | same)
      · exact old
      · exact .inl ⟨2, by omega, rfl⟩
      · exact .inl ⟨3, by omega, rfl⟩
      · exact .inr same
  · rw [flag]
    exact exists_congr fun lane => by rw [← both, ← exec_mask]

/-- The words of a turn cover the next 8 bytes of every active lane. -/
theorem stored_step (fits : ∀ lane : Fin 64, r₀.exec[lane] = true → count lane % 8 = 0 ∧ from' lane + count lane < 2 ^ 32)
    {t : Nat} {r : Regs} (bulk : Bulk v s r₀ from' count t r) (byte : Nat) :
    stored r₀ from' count (t + 1) byte ↔ stored r₀ from' count t byte ∨
      ∃ entry ∈ bulkWords r v, entry.1 ≤ byte ∧ byte < entry.1 + 4 := by
  have active : ∀ lane : Fin 64, r.exec[lane] = true ↔ r₀.exec[lane] = true ∧ 8 * t < count lane := fun lane => by
    rw [bulk.exec, Bool.and_eq_true, decide_eq_true_eq]
  have zeros : ∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr (v + 2))[lane] = 0 ∧ (r.vgpr (v + 3))[lane] = 0 :=
    fun lane on => bulk.zeros lane ((active lane).mp on).1
  constructor
  · rintro ⟨lane, on₀, low, high⟩
    have size := fits lane on₀
    by_cases old : byte < from' lane + min (8 * t) (count lane)
    · exact .inl ⟨lane, on₀, low, old⟩
    right
    have more : 8 * t < count lane := by omega
    have on := (active lane).mpr ⟨on₀, more⟩
    have place := bulk.addr lane on₀ more.le
    by_cases first : byte < from' lane + 8 * t + 4
    · exact ⟨((r.vgpr v)[lane].toNat, 0), (bulkWords_mem r v zeros _).mpr ⟨rfl, lane, on, .inl rfl⟩, by
        simp only; omega⟩
    · exact ⟨((r.vgpr v)[lane].toNat + 4, 0), (bulkWords_mem r v zeros _).mpr ⟨rfl, lane, on, .inr rfl⟩, by
        simp only; omega⟩
  · rintro (⟨lane, on₀, low, high⟩ | ⟨entry, member, low, high⟩)
    · exact ⟨lane, on₀, low, by omega⟩
    · obtain ⟨-, lane, on, place⟩ := (bulkWords_mem r v zeros entry).mp member
      obtain ⟨on₀, more⟩ := (active lane).mp on
      have size := fits lane on₀
      have at_ := bulk.addr lane on₀ more.le
      exact ⟨lane, on₀, by omega, by omega⟩

theorem masked_size (word : Word) (bits : Nat) :
    (BitVec.ofNat 32 (2 ^ min bits 32 - 1) &&& word).toNat = word.toNat % 2 ^ min bits 32 := by
  have small : 2 ^ min bits 32 ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) (Nat.min_le_right ..)
  have positive := Nat.two_pow_pos (min bits 32)
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]

theorem bulk_start (free : s + 4 ≤ execReg) (addr size : VSrc)
    (apart : ∀ index : Nat, VSrc.vgpr index ∈ [addr, size] → index < v ∨ v + 4 ≤ index) (bits : Nat) (r₀ : Regs) :
    ∃ r', Run (bulkStart v s bits addr size) r₀ r' ∧
      Bulk v s r₀ (fun lane => (r₀.vsrc lane addr).toNat)
        (fun lane => (r₀.vsrc lane size).toNat % 2 ^ min bits 32) 0 r' := by
  obtain ⟨r₁, run₁, writes₁, keeps₁⟩ := vector_step (r := r₀) (instr := .vop1 .mov v addr)
    (value := fun lane => r₀.vsrc lane addr) fun _ => rfl
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁) 
    (instr := .vop2 .and (v + 1) (.scalar (.lit (BitVec.ofNat 32 (2 ^ min bits 32 - 1)))) size)
    (value := fun lane => BitVec.ofNat 32 (2 ^ min bits 32 - 1) &&& r₁.vsrc lane size) fun _ => rfl
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂) (instr := .vop1 .mov (v + 2) (.scalar (.lit 0)))
    (value := fun _ => 0) fun _ => rfl
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃) (instr := .vop1 .mov (v + 3) (.scalar (.lit 0)))
    (value := fun _ => 0) fun _ => rfl
  obtain ⟨r₅, run₅, saved, keeps₅⟩ := copy_pair r₄ s execReg
  obtain ⟨r₆, run₆, differ, keeps₆⟩ := compare_zero r₅ (s + 2) (v + 1)
  obtain ⟨r₇, run₇, both, -, keeps₇⟩ := and_lanes r₆ execReg execReg (s + 2)
  have e₁ : r₁.exec = r₀.exec := keeps₁.sameExec (by simp)
  have e₂ : r₂.exec = r₀.exec := (keeps₂.sameExec (by simp)).trans e₁
  have e₃ : r₃.exec = r₀.exec := (keeps₃.sameExec (by simp)).trans e₂
  have e₄ : r₄.exec = r₀.exec := (keeps₄.sameExec (by simp)).trans e₃
  have e₅ : r₅.exec = r₀.exec := (keeps₅.sameExec (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₄
  have e₆ : r₆.exec = r₀.exec := (keeps₆.sameExec (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₅
  have source : ∀ lane, r₁.vsrc lane size = r₀.vsrc lane size :=
    keeps₁.sameSource size (fun index same inside => by
      have := apart index (by simp [same])
      rw [List.mem_singleton] at inside
      omega) (by simp)
  have vector : ∀ index, r₇.vgpr index = r₄.vgpr index := fun index =>
    ((keeps₇.1 index (by simp)).trans (keeps₆.1 index (by simp))).trans (keeps₅.1 index (by simp))
  have left : ∀ lane : Fin 64, r₀.exec[lane] = true → 
      (r₄.vgpr (v + 1))[lane] = BitVec.ofNat 32 (2 ^ min bits 32 - 1) &&& r₀.vsrc lane size := fun lane on => by
    rw [keeps₄.1 (v + 1) (by simp), keeps₃.1 (v + 1) (by simp), writes₂.active lane (by rw [e₁]; exact on), source]
  refine ⟨r₇, (((((run₁.append run₂).append run₃).append run₄).append run₅).append run₆).append run₇,
    ⟨fun lane => ?_, fun lane on _ => ?_, fun lane on _ => ?_, fun lane on => ?_, fun lane => ?_, ?_⟩⟩
  · rw [exec_mask, both, ← exec_mask, differ, e₆, e₅, keeps₅.1 (v + 1) (by simp)]
    cases on : r₀.exec[lane] with
    | false => rfl
    | true =>
      rw [left lane on, masked_size, Bool.true_and, Bool.true_and, Bool.true_and]
      exact decide_eq_decide.mpr (by omega)
  · rw [vector, keeps₄.1 v (by simp), keeps₃.1 v (by simp), keeps₂.1 v (by simp), writes₁.active lane on]
    rfl
  · rw [vector, left lane on, masked_size]
    rfl
  · rw [vector, vector, writes₄.active lane (by rw [e₃]; exact on), keeps₄.1 (v + 2) (by simp),
      writes₃.active lane (by rw [e₂]; exact on)]
    exact ⟨rfl, rfl⟩
  · rw [(keeps₆.append keeps₇).sameMask s
      (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; omega)
      (by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; omega), saved, ← exec_mask, e₄]
  · refine ((((((keeps₁.append keeps₂).append keeps₃).append keeps₄).append keeps₅).append keeps₆).append keeps₇).mono
      ?_ ?_
    · intro index member
      simp only [List.append_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      simp only [List.mem_map, List.mem_range]
      exact ⟨index - v, by omega, by omega⟩
    · intro index member
      simp only [List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil, or_false]
      by_cases special : index = execReg ∨ index = execReg + 1
      · exact .inr special
      · exact .inl ⟨index - s, by omega, by omega⟩

end Loop

/-- A memory operation and then registers, as one turn of a loop. -/
theorem memory_turn {program : Program} (target : Target) {instr : Instr} {code : List Instr} {op : Pending}
    {queue : Queue} {r' : Regs} {pc stop : Nat} (w : Wave) (running : w.status = .running) (here : w.pc = pc)
    (effect : ∀ next, instr.effect w.regs next = .memory queue op) (calm : op.spills = [])
    (run : Run code w.regs r')
    (placed : PlacedAt program pc (idle maxStates ++ padded target (instr :: code) ++ idle maxStates) stop) :
    Walk program w (idle maxStates ++ padded target (instr :: code) ++ idle maxStates)
        { w.enqueue queue op with regs := r', pc := stop } ∧
      wellSpaced target (idle maxStates ++ padded target (instr :: code)) = true := by
  refine ⟨?_, wellSpaced_idle _ _ _ (padded_spaced ..)⟩
  have split : ∀ (first : List Instr) {pc stop second}, PlacedAt program pc (first ++ second) stop →
      ∃ middle, PlacedAt program pc first middle ∧ PlacedAt program middle second stop := by
    intro first
    induction first with
    | nil => exact fun placed => ⟨_, .nil _, placed⟩
    | cons head first step =>
      intro pc stop second placed
      cases placed with
      | cons fetch rest =>
        obtain ⟨middle, before, after⟩ := step rest
        exact ⟨middle, .cons fetch before, after⟩
  rw [List.append_assoc] at placed ⊢
  obtain ⟨issueAt, before, after⟩ := split _ placed
  have walk₁ := (run_idle maxStates w.regs).walk before w running here rfl
  cases after with
  | @cons _ _ size _ _ fetch rest =>
    refine walk₁.append (.cons fetch (.memory running fetch (effect _)) ?_)
    have tail := ((run_idle (statesAfter target instr code) w.regs).append (padded_expected target code _ _ run).1).append
      (run_idle maxStates r')
    cases queue with
    | vm => exact tail.walk rest { w.enqueue .vm op with pc := issueAt + size } running rfl (Wave.enqueue_regs calm)
    | lgkm => exact tail.walk rest { w.enqueue .lgkm op with pc := issueAt + size } running rfl (Wave.enqueue_regs calm)
    | flat => exact tail.walk rest { w.enqueue .flat op with pc := issueAt + size } running rfl (Wave.enqueue_regs calm)

theorem store_bulk_expected : StoreBulkExpected := by
  intro program target v s bits start top bottom stop addr size given free width apart enter loop leave w running here
    from' whole low fitsWhole
  let count (lane : Fin 64) := (w.regs.vsrc lane size).toNat % 2 ^ min bits 32
  have same : ∀ lane : Fin 64, w.regs.exec[lane] = true → whole lane = count lane := fun lane on => by
    have := (fitsWhole lane on).2
    simp only [whole, count, low] at this ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at width
    rcases width with rfl | rfl | rfl | rfl | rfl <;> norm_num at this ⊢ <;> omega
  have fits : ∀ lane : Fin 64, w.regs.exec[lane] = true → count lane % 8 = 0 ∧ from' lane + count lane < 2 ^ 32 :=
    fun lane on => same lane on ▸ fitsWhole lane on
  obtain ⟨r₁, run₁, bulk₁⟩ := bulk_start (v := v) free addr size apart bits w.regs
  obtain ⟨paddedRun, spaced₁, -⟩ := padded_expected target _ _ _ run₁
  have walk₁ := (paddedRun.append (run_idle maxStates r₁)).walk enter w running here rfl
  -- The number of turns: the most that a lane needs, and at least one.
  let longest := (Finset.univ.filter fun lane : Fin 64 => w.regs.exec[lane] = true).sup fun lane => count lane / 8
  have most : ∀ lane : Fin 64, w.regs.exec[lane] = true → count lane / 8 ≤ longest := fun lane on =>
    Finset.le_sup (f := fun lane => count lane / 8) (Finset.mem_filter.mpr ⟨Finset.mem_univ lane, on⟩)
  have reached : ∀ t, t < longest → ∃ lane : Fin 64, w.regs.exec[lane] = true ∧ t < count lane / 8 := fun t less => by
    obtain ⟨lane, member, more⟩ := (Finset.lt_sup_iff).mp less
    exact ⟨lane, (Finset.mem_filter.mp member).2, more⟩
  let state (n : Nat) (u : Wave) : Prop := ∃ t ops, t + n = max 1 longest ∧ Bulk v s w.regs from' count t u.regs ∧
    u.vm = w.vm ∧ u.lgkm = w.lgkm ++ ops ∧ Zeroes ops (stored w.regs from' count t)
  obtain ⟨branch, offset, bsize, placed, fetch, back, rfl⟩ := loop
  have turn : ∀ n u, state (n + 1) u → u.status = .running → u.pc = top →
      ∃ (list : List Instr) (u' : Wave), Walk program u (list ++ idle maxStates) u' ∧ u'.status = .running ∧
        u'.pc = branch ∧ state n u' ∧ (u'.regs.scc = true ↔ n ≠ 0) ∧ wellSpaced target list = true := by
    rintro n u ⟨t, ops, total, bulk, vm, lgkm, zeroes⟩ running' here'
    obtain ⟨r', run, after, flag⟩ := bulk_step free fits bulk
    have effect : ∀ next, (Instr.dsWrite64 v (v + 2) 0).effect u.regs next =
        .memory .lgkm (.store .lds (bulkWords u.regs v) 2) := fun _ => rfl
    obtain ⟨walk, spaced⟩ := memory_turn target u running' here' effect rfl run placed
    have zeros : ∀ lane : Fin 64, u.regs.exec[lane] = true →
        (u.regs.vgpr (v + 2))[lane] = 0 ∧ (u.regs.vgpr (v + 3))[lane] = 0 := fun lane on => by
      rw [bulk.exec, Bool.and_eq_true] at on
      exact bulk.zeros lane on.1
    refine ⟨_, _, walk, running', rfl, ⟨t + 1, ops ++ [.store .lds (bulkWords u.regs v) 2], by omega, after, vm, ?_,
      zeroes.push _ (fun entry member => ((bulkWords_mem u.regs v zeros entry).mp member).1)
        (stored_step fits bulk)⟩, ?_, spaced⟩
    · change u.lgkm ++ _ = _
      rw [lgkm, List.append_assoc]
    · change r'.scc = true ↔ _
      rw [flag]
      simp only [after.exec, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨lane, on, more⟩
        have := most lane on
        have := (fits lane on).1
        omega
      · intro more
        obtain ⟨lane, on, further⟩ := reached (t + 1) (by omega)
        exact ⟨lane, on, by omega⟩
  obtain ⟨n, turns⟩ : ∃ n, max 1 longest = n + 1 := ⟨max 1 longest - 1, by omega⟩
  obtain ⟨list, w₂, walk₂, running₂, pc₂, ⟨t, ops, total, bulk, vm, lgkm, zeroes⟩, spaced₂⟩ :=
    walk_loop target fetch back state (fun _ _ _ same => same) turn n { w with regs := r₁, pc := top }
      ⟨0, [], by omega, bulk₁, rfl, (List.append_nil _).symm, by
        have none_ : stored w.regs from' count 0 = fun _ => False := by
          funext byte
          simp only [stored, eq_iff_iff, iff_false, not_exists, not_and]
          intros
          omega
        rw [none_]
        exact Zeroes.none⟩ running rfl
  obtain ⟨r₃, run₃, exec₃, keeps₃⟩ := copy_pair w₂.regs execReg s
  have walk₃ := ((run_idle maxStates w₂.regs).append run₃).walk leave w₂ running₂ pc₂ rfl
  have execs : ∀ lane : Fin 64, r₃.exec[lane] = w.regs.exec[lane] := fun lane => by
    rw [exec_mask, exec₃, bulk.saved]
  have pairs : r₃.pair execReg = w.regs.pair execReg := by
    apply BitVec.eq_of_getLsbD_eq
    intro i bound
    have := execs ⟨i, bound⟩
    rwa [exec_get, exec_get] at this
  have covered : ∀ byte, stored w.regs from' count t byte ↔
      ∃ lane : Fin 64, w.regs.exec[lane] = true ∧ from' lane ≤ byte ∧ byte < from' lane + count lane := fun byte =>
    exists_congr fun lane => and_congr_right fun on => and_congr_right fun _ => by
      have := most lane on
      have := (fits lane on).1
      omega
  refine ⟨_, _, ops, (walk₁.append walk₂).append walk₃, ?_, running₂, rfl, vm, lgkm, zeroes.1,
    fun memory orders match_ byte => ⟨fun inside => ?_, fun outside => ?_⟩, by simp only [Regs.exec, pairs],
    fun index outside => ?_, fun index outside => ?_⟩
  · rw [← List.append_assoc]
    exact joined_expected target _ _ (joined_expected target _ _ spaced₁ spaced₂) rfl
  · obtain ⟨lane, on, low, high⟩ := inside
    exact (zeroes.2 memory orders match_ byte).1 ((covered byte).mpr ⟨lane, on, low, same lane on ▸ high⟩)
  · refine (zeroes.2 memory orders match_ byte).2 fun inside => ?_
    obtain ⟨lane, on, low, high⟩ := (covered byte).mp inside
    have := outside lane on
    rw [same lane on] at this
    omega
  · exact (keeps₃.1 index (by simp)).trans (bulk.keeps.1 index outside)
  · by_cases special : index = execReg ∨ index = execReg + 1
    · have both := (group_loop_expected.pair_eq_iff_of r₃ w.regs execReg).mp pairs
      rcases special with rfl | rfl
      · exact both.1
      · exact both.2
    · have away : index ∉ [execReg, execReg + 1] := by simpa using special
      exact (keeps₃.2 index away).trans (bulk.keeps.2 index (by
        rw [List.mem_append]
        exact fun member => member.elim outside away))

end AMDGPU.Lowering.Rows
