import AMDGPU.Reconstruct.Loads
import AMDGPU.Reconstruct.Refute
import AMDGPU.Semantics.MachineBehaviour
import Mathlib.Data.Nat.Prime.Basic

/-!
Termination of a program without loops, whatever memory holds. No condition on the launch is needed: of a
conditional branch both ways are followed, and races, global addresses outside the buffers and stores to the
arguments cannot stop a wave. What can stop one is an instruction without a meaning, here a buffer resource
that is not raw and an LDS address that is not aligned. `ends` follows the paths of the program with what is known of
scalar registers and of the alignment of vector registers.
-/

namespace AMDGPU.Lowering.Termination

open AMDGPU

/-- What is known of a scalar register. -/
inductive Fact where
  | const (value : Word)
  /-- The upper half is zero. -/
  | low
  deriving DecidableEq, Repr

def Fact.Holds (value : Word) : Fact → Prop
  | .const known => value = known
  | .low => value.extractLsb' 16 16 = 0

/-- Facts about registers, and the registers that outstanding loads will write. -/
structure Known where
  facts : List (SReg × Fact) := []
  loading : List SReg := []
  /-- A divisor of the value of a vector register in every enabled lane. -/
  aligned : List (VReg × Nat) := []
  /-- The vector registers that outstanding operations of the two queues will write. -/
  vloading : List VReg := []
  dloading : List VReg := []

namespace Known

def find (k : Known) (reg : SReg) : Option Fact := (k.facts.find? (·.1 == reg)).map (·.2)

def drop (k : Known) (regs : List SReg) : Known :=
  { k with facts := k.facts.filter fun fact => !regs.contains fact.1 }

/-- A fact about a register that no outstanding load writes. -/
def add (k : Known) (reg : SReg) (fact : Option Fact) : Known :=
  match fact with
  | some fact => if k.loading.contains reg then k else { k with facts := (reg, fact) :: k.facts }
  | none => k

def source (k : Known) : SSrc → Option Fact
  | .lit value => some (.const value)
  | .reg reg => k.find reg

/-- The registers are a raw buffer resource. -/
def raw (k : Known) (resource : SReg) : Bool :=
  (match k.find (resource + 1) with
    | some .low => true
    | some (.const value) => value.extractLsb' 16 16 == 0
    | none => false) &&
  match k.find (resource + 3) with
    | some (.const value) => rawFormat value
    | _ => false

def alignment (k : Known) (reg : VReg) : Nat := ((k.aligned.find? (·.1 == reg)).map (·.2)).getD 1

def sourceAlignment (k : Known) : VSrc → Nat
  | .vgpr reg => k.alignment reg
  | .scalar source => match k.source source with
    | some (.const value) => Nat.gcd value.toNat (2 ^ 32)
    | _ => 1

/-- What a shift to the left makes a divisor. -/
def shiftAlignment : VSrc → Nat
  | .scalar (.lit amount) => 2 ^ (amount.toNat % 32)
  | _ => 1

/-- A divisor of the result of an instruction. -/
def result? (k : Known) : Instr → Option (VReg × Nat)
  | .vop1 .mov dst a => some (dst, k.sourceAlignment a)
  | .vop2 .and dst a b => some (dst, max (k.sourceAlignment a) (k.sourceAlignment b))
  | .vop2 .or dst a b | .vop2 .addU32 dst a b => some (dst, Nat.gcd (k.sourceAlignment a) (k.sourceAlignment b))
  | .vop2 .lshlrev dst a _ => some (dst, shiftAlignment a)
  | .vop3 .addLshl dst _ _ c => some (dst, shiftAlignment c)
  | .vop3 .lshlAdd dst _ b c | .vop3 .lshlOr dst _ b c =>
    some (dst, Nat.gcd (shiftAlignment b) (k.sourceAlignment c))
  | .vop3 .add3 dst a b c | .vop3 .or3 dst a b c =>
    some (dst, Nat.gcd (Nat.gcd (k.sourceAlignment a) (k.sourceAlignment b)) (k.sourceAlignment c))
  | .vop3 .andOr dst a b c =>
    some (dst, Nat.gcd (max (k.sourceAlignment a) (k.sourceAlignment b)) (k.sourceAlignment c))
  | _ => none

/-- The address of an LDS access is a multiple of `align`. -/
def fits (k : Known) (align : Nat) (addr : VReg) (offset : Option Nat) : Bool :=
  match offset with
  | some offset => k.alignment addr % align == 0 && offset % align == 0
  | none => true

/-- The memory operations that are defined whatever memory holds, with their queue and what they load into scalar
registers. -/
def memory? (k : Known) : Instr → Option (Queue × List SReg)
  | .sload count dst _ _ => if dst + count ≤ execReg then some (.lgkm, (List.range count).map (dst + ·)) else none
  | .bufferLoad _ _ _ resource _ | .bufferStore _ _ resource _ => if k.raw resource then some (.vm, []) else none
  | .load _ _ (.buffer _ resource _) | .store _ _ (.buffer _ resource _) =>
    if k.raw resource then some (.vm, []) else none
  | .load _ _ (.lds ..) | .store _ _ (.lds ..) | .dsRead32 .. | .dsWrite64 .. => some (.lgkm, [])
  | .load _ _ (.global ..) | .store _ _ (.global ..) | .load _ _ (.globalBase ..) | .store _ _ (.globalBase ..) =>
    some (.vm, [])
  | .dsRead align _ addr offsets => if k.fits align addr offsets.head? then some (.lgkm, []) else none
  | .dsWrite align addr words => if k.fits align addr (words.head?.map (·.2)) then some (.lgkm, []) else none
  | _ => none

/-- The instructions that only write registers and go on. -/
def plain : Instr → Bool
  | .nop _ | .smov .. | .smov64 .. | .sop2 .. | .sand64 .. | .scselect64 .. | .scmpEqU32 .. | .readfirstlane ..
  | .vop1 .. | .vop2 .. | .vop3 .. | .vcmpGtI32 .. | .vcndmask .. | .movDpp .. | .movDppRows .. | .pk2 .. | .pkFma ..
  | .sop1 .. | .saddCarry .. | .sshift64 .. | .scmp64 .. | .saveexec .. | .sop64 .. | .scselect32 .. | .scmp ..
  | .fop1 .. | .fop2 .. | .fop3 .. | .addDpp .. | .vcmp .. | .madU64 .. | .madI64 .. | .pkSel2 .. | .pkSelFma ..
  | .pkMov .. | .vmov64 .. | .lshlAdd64 .. | .vcmp64 .. | .shift64 .. | .addCarry .. | .mbcnt .. => true
  | _ => false

/-- What is known after an instruction that only writes registers. -/
def write (k : Known) (instr : Instr) : Known :=
  let rest := k.drop instr.swrites
  match instr with
  | .smov dst src => rest.add dst (k.source src)
  | .smov64 dst (.reg src) => (rest.add dst (k.find src)).add (dst + 1) (k.find (src + 1))
  | .sop2 .andB32 dst _ (.lit mask) => if mask = 0xffff then rest.add dst (some .low) else rest
  | _ => rest

/-- `write`, and what is known of alignment. -/
def next (k : Known) (instr : Instr) : Known :=
  let kept := if instr.swrites.any fun reg => reg == execReg || reg == execReg + 1 then []
    else k.aligned.filter fun entry => !instr.vwrites.contains entry.1
  { k.write instr with
    aligned := match k.result? instr with
      | some entry => if k.vloading.contains entry.1 || k.dloading.contains entry.1 then kept else entry :: kept
      | none => kept
    vloading := k.vloading
    dloading := k.dloading }

/-- What is known after the issue of a memory operation. -/
def issued (k : Known) (instr : Instr) (queue : Queue) (regs : List SReg) : Known :=
  { k.drop regs with
    loading := regs ++ k.loading
    aligned := k.aligned.filter fun entry => !instr.vwrites.contains entry.1
    vloading := if queue = .vm then instr.vwrites ++ k.vloading else k.vloading
    dloading := if queue = .vm then k.dloading else instr.vwrites ++ k.dloading }

/-- What is known after a wait. -/
def waited (k : Known) (vm lgkm : Option Nat) : Known :=
  { k with
    loading := if lgkm = some 0 then [] else k.loading
    vloading := if vm = some 0 then [] else k.vloading
    dloading := if lgkm = some 0 then [] else k.dloading }

end Known

/-- Every path from `pc` ends within `n` instructions, and all of them have a meaning. -/
def ends (program : Program) : Nat → Nat → Known → Bool
  | 0, _, _ => false
  | n + 1, pc, k =>
    match program pc with
    | none => false
    | some (instr, size) =>
      match instr with
      | .endpgm => true
      | .branch offset => ends program n (((pc + size : Nat) : Int) + offset).toNat k
      | .cbranch _ offset => ends program n (pc + size) k && ends program n (((pc + size : Nat) : Int) + offset).toNat k
      | .waitcnt vm lgkm => ends program n (pc + size) (k.waited vm (if lgkm then some 0 else none))
      | .waitLgkm count => ends program n (pc + size) (k.waited none (some count))
      | .waitBoth vm lgkm => ends program n (pc + size) (k.waited (some vm) (some lgkm))
      | .barrier => ends program n (pc + size) k
      | instr => if Known.plain instr then ends program n (pc + size) (k.next instr) else
          match k.memory? instr with
          | some (queue, regs) => ends program n (pc + size) (k.issued instr queue regs)
          | none => false

/-! ### One wave -/

def Known.Holds (k : Known) (r : Regs) : Prop :=
  ∀ fact ∈ k.facts, fact.2.Holds (r.sgpr fact.1) ∧ fact.1 ∉ k.loading

theorem Known.Holds.find {k : Known} {r : Regs} (holds : k.Holds r) {reg : SReg} {fact : Fact}
    (found : k.find reg = some fact) : fact.Holds (r.sgpr reg) := by
  obtain ⟨entry, first, rfl⟩ := Option.map_eq_some_iff.mp found
  have here := (holds entry (List.mem_of_find?_eq_some first)).1
  have same := List.find?_some first
  simp only [beq_iff_eq] at same
  rwa [same] at here

theorem Known.Holds.drop {k : Known} {r r' : Regs} (holds : k.Holds r) {regs : List SReg}
    (kept : ∀ reg, reg ∉ regs → r'.sgpr reg = r.sgpr reg) : (k.drop regs).Holds r' := by
  intro fact member
  simp only [Known.drop, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at member
  rw [kept _ member.2]
  exact holds fact member.1

theorem Known.Holds.add {k : Known} {r : Regs} (holds : k.Holds r) {reg : SReg} {fact : Option Fact}
    (new : ∀ f, fact = some f → f.Holds (r.sgpr reg)) : (k.add reg fact).Holds r := by
  unfold Known.add
  split
  · rename_i f
    split
    · exact holds
    · rename_i free
      intro entry member
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨new _ rfl, fun inside => free (by simpa using inside)⟩
      · exact holds entry member
  · exact holds

theorem Known.Holds.source {k : Known} {r : Regs} (holds : k.Holds r) {src : SSrc} {fact : Fact}
    (found : k.source src = some fact) : fact.Holds (r.ssrc src) := by
  cases src with
  | reg reg => exact holds.find found
  | lit value => cases found; rfl

theorem Known.Holds.raw {k : Known} {r : Regs} (holds : k.Holds r) {resource : SReg}
    (raw : k.raw resource = true) : ∃ buffer, r.buffer? resource = some buffer := by
  unfold Known.raw at raw
  rw [Bool.and_eq_true] at raw
  obtain ⟨upper, format⟩ := raw
  have one : (r.sgpr (resource + 1)).extractLsb' 16 16 = 0 := by
    split at upper
    · rename_i found; exact holds.find found
    · rename_i value found
      have here : r.sgpr (resource + 1) = value := holds.find found
      rw [here]; exact beq_iff_eq.mp upper
    · cases upper
  have three : rawFormat (r.sgpr (resource + 3)) = true := by
    split at format
    · rename_i value found
      have here : r.sgpr (resource + 3) = value := holds.find found
      rw [here]; exact format
    · cases format
  have two : (r.sgpr (resource + 1)).extractLsb' 30 2 = 0 := by
    ext k small
    have bit := congrArg (·.getLsbD (14 + k)) one
    simp only [BitVec.getLsbD_extractLsb', BitVec.getElem_extractLsb'] at bit ⊢
    rw [decide_eq_true (by omega), Bool.true_and, ← Nat.add_assoc] at bit
    simpa using bit
  exact ⟨_, by unfold Regs.buffer?; exact ite_eq_left ⟨two, three⟩⟩

/-- The alignment facts hold, and no outstanding operation will write their registers. -/
structure Known.Aligned (k : Known) (r : Regs) : Prop where
  /-- No outstanding load writes `EXEC`. -/
  free : execReg ∉ k.loading ∧ execReg + 1 ∉ k.loading
  each : ∀ entry ∈ k.aligned, entry.2 ∣ 2 ^ 32 ∧ entry.1 ∉ k.vloading ∧ entry.1 ∉ k.dloading ∧
    ∀ lane : Fin 64, r.exec[lane] = true → entry.2 ∣ (r.vgpr entry.1)[lane].toNat

theorem Known.Aligned.alignment {k : Known} {r : Regs} (aligned : k.Aligned r) (reg : VReg) :
    k.alignment reg ∣ 2 ^ 32 ∧ ∀ lane : Fin 64, r.exec[lane] = true → k.alignment reg ∣ (r.vgpr reg)[lane].toNat := by
  unfold Known.alignment
  cases found : k.aligned.find? (·.1 == reg) with
  | none => exact ⟨one_dvd _, fun _ _ => one_dvd _⟩
  | some entry =>
    have same := List.find?_some found
    simp only [beq_iff_eq] at same
    obtain ⟨divides, -, -, lanes⟩ := aligned.each entry (List.mem_of_find?_eq_some found)
    exact ⟨divides, fun lane on => same ▸ lanes lane on⟩

theorem Known.Aligned.source {k : Known} {r : Regs} (aligned : k.Aligned r) (holds : k.Holds r) (src : VSrc) :
    k.sourceAlignment src ∣ 2 ^ 32 ∧
      ∀ lane : Fin 64, r.exec[lane] = true → k.sourceAlignment src ∣ (r.vsrc lane src).toNat := by
  cases src with
  | vgpr reg => exact aligned.alignment reg
  | scalar source =>
    unfold Known.sourceAlignment
    dsimp only
    split
    · rename_i value found
      have same : r.ssrc source = value := holds.source found
      refine ⟨Nat.gcd_dvd_right _ _, fun lane _ => ?_⟩
      change _ ∣ (r.ssrc source).toNat
      rw [same]; exact Nat.gcd_dvd_left _ _
    · exact ⟨one_dvd _, fun _ _ => one_dvd _⟩

section Divisors

variable {d : Nat} (word : d ∣ 2 ^ 32) {x y : Word}
include word

theorem dvd_add (left : d ∣ x.toNat) (right : d ∣ y.toNat) : d ∣ (x + y).toNat := by
  rw [BitVec.toNat_add]; exact (Nat.dvd_mod_iff word).mpr (Nat.dvd_add left right)

theorem dvd_or (left : d ∣ x.toNat) (right : d ∣ y.toNat) : d ∣ (x ||| y).toNat := by
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp word
  rw [BitVec.toNat_or, Nat.dvd_iff_mod_eq_zero, Nat.or_mod_two_pow, Nat.mod_eq_zero_of_dvd left, Nat.mod_eq_zero_of_dvd right]
  rfl

theorem dvd_and (either : d ∣ x.toNat ∨ d ∣ y.toNat) : d ∣ (x &&& y).toNat := by
  obtain ⟨k, -, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp word
  rw [BitVec.toNat_and, Nat.dvd_iff_mod_eq_zero, Nat.and_mod_two_pow]
  rcases either with zero | zero <;> rw [Nat.mod_eq_zero_of_dvd zero] <;> simp

end Divisors

theorem dvd_max {a b x y : Nat} (left : a ∣ x) (right : b ∣ y) : max a b ∣ x ∨ max a b ∣ y := by
  rcases Nat.le_total a b with less | less
  · rw [Nat.max_eq_right less]; exact .inr right
  · rw [Nat.max_eq_left less]; exact .inl left

theorem max_word {a b : Nat} (left : a ∣ 2 ^ 32) (right : b ∣ 2 ^ 32) : max a b ∣ 2 ^ 32 := by
  rcases Nat.le_total a b with less | less
  · rwa [Nat.max_eq_right less]
  · rwa [Nat.max_eq_left less]

theorem shift_word (src : VSrc) : Known.shiftAlignment src ∣ 2 ^ 32 := by
  unfold Known.shiftAlignment
  split
  · exact Nat.pow_dvd_pow 2 (Nat.le_of_lt (Nat.mod_lt _ (by decide)))
  · exact one_dvd _

theorem shift_dvd (r : Regs) (lane : Fin 64) (src : VSrc) (x : Word) :
    Known.shiftAlignment src ∣ (x <<< ((r.vsrc lane src).toNat % 32)).toNat := by
  have word := shift_word src
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
  refine (Nat.dvd_mod_iff word).mpr (Dvd.dvd.mul_left ?_ _)
  unfold Known.shiftAlignment
  split
  · exact Nat.dvd_refl _
  · exact one_dvd _

/-- What `result?` says of the one register that the instruction writes. -/
theorem result_sound {k : Known} {r : Regs} (holds : k.Holds r) (aligned : k.Aligned r) {instr : Instr}
    {entry : VReg × Nat} (result : k.result? instr = some entry) (next : Nat) :
    entry.2 ∣ 2 ^ 32 ∧ ∃ value : Fin 64 → Word, instr.effect r next = .regs [.v entry.1 r.exec (Vector.ofFn value)] next ∧
      ∀ lane : Fin 64, r.exec[lane] = true → entry.2 ∣ (value lane).toNat := by
  have source := aligned.source holds
  have both (a b : Nat) (left : a ∣ 2 ^ 32) : Nat.gcd a b ∣ 2 ^ 32 := (Nat.gcd_dvd_left _ _).trans left
  have left (a b : Nat) {x : Nat} (divides : a ∣ x) : Nat.gcd a b ∣ x := (Nat.gcd_dvd_left _ _).trans divides
  have right (a b : Nat) {x : Nat} (divides : b ∣ x) : Nat.gcd a b ∣ x := (Nat.gcd_dvd_right _ _).trans divides
  unfold Known.result? at result
  split at result
  all_goals first
    | cases result
    | skip
  · rename_i a
    exact ⟨(source a).1, _, rfl, fun lane on => (source a).2 lane on⟩
  · rename_i a b
    have word := max_word (source a).1 (source b).1
    exact ⟨word, _, rfl, fun lane on => dvd_and word (dvd_max ((source a).2 lane on) ((source b).2 lane on))⟩
  · rename_i a b
    have word := both _ (k.sourceAlignment b) (source a).1
    exact ⟨word, _, rfl, fun lane on => dvd_or word (left _ _ ((source a).2 lane on)) (right _ _ ((source b).2 lane on))⟩
  · rename_i a b
    have word := both _ (k.sourceAlignment b) (source a).1
    exact ⟨word, _, rfl, fun lane on => dvd_add word (left _ _ ((source a).2 lane on)) (right _ _ ((source b).2 lane on))⟩
  · rename_i a b
    exact ⟨shift_word a, _, rfl, fun lane _ => shift_dvd r lane a _⟩
  · rename_i a b c
    exact ⟨shift_word c, _, rfl, fun lane _ => shift_dvd r lane c _⟩
  · rename_i a b c
    have word := both _ (k.sourceAlignment c) (shift_word b)
    exact ⟨word, _, rfl, fun lane on => dvd_add word (left _ _ (shift_dvd r lane b _)) (right _ _ ((source c).2 lane on))⟩
  · rename_i a b c
    have word := both _ (k.sourceAlignment c) (shift_word b)
    exact ⟨word, _, rfl, fun lane on => dvd_or word (left _ _ (shift_dvd r lane b _)) (right _ _ ((source c).2 lane on))⟩
  · rename_i a b c
    have first := both _ (k.sourceAlignment b) (source a).1
    have word := both _ (k.sourceAlignment c) first
    exact ⟨word, _, rfl, fun lane on => dvd_add word
      (dvd_add word (left _ _ (left _ _ ((source a).2 lane on))) (left _ _ (right _ _ ((source b).2 lane on))))
      (right _ _ ((source c).2 lane on))⟩
  · rename_i a b c
    have first := both _ (k.sourceAlignment b) (source a).1
    have word := both _ (k.sourceAlignment c) first
    exact ⟨word, _, rfl, fun lane on => dvd_or word
      (dvd_or word (left _ _ (left _ _ ((source a).2 lane on))) (left _ _ (right _ _ ((source b).2 lane on))))
      (right _ _ ((source c).2 lane on))⟩
  · rename_i a b c
    have first := max_word (source a).1 (source b).1
    have word := both _ (k.sourceAlignment c) first
    exact ⟨word, _, rfl, fun lane on => dvd_or word
      (left _ _ (dvd_and first (dvd_max ((source a).2 lane on) ((source b).2 lane on))))
      (right _ _ ((source c).2 lane on))⟩

theorem write_loading (k : Known) (instr : Instr) : (k.write instr).loading = k.loading := by
  have add (k : Known) (reg : SReg) (fact : Option Fact) : (k.add reg fact).loading = k.loading := by
    unfold Known.add; repeat' split
    all_goals rfl
  unfold Known.write
  dsimp only
  repeat' split
  all_goals simp only [add, Known.drop]

theorem exec_kept {r : Regs} {writes : List RegWrite} (low : ∀ value, .s execReg value ∉ writes)
    (high : ∀ value, .s (execReg + 1) value ∉ writes) : (r.setAll writes).exec = r.exec := by
  unfold Regs.exec Regs.pair
  rw [Regs.setAll_sgpr _ _ _ low, Regs.setAll_sgpr _ _ _ high]

theorem Known.Aligned.next {k : Known} {r : Regs} (aligned : k.Aligned r) (holds : k.Holds r) {instr : Instr}
    {writes : List RegWrite} {pc : Nat} (effect : instr.effect r pc = .regs writes pc)
    (scalars : ∀ reg value, .s reg value ∈ writes → reg ∈ instr.swrites)
    (vectors : ∀ reg mask value, .v reg mask value ∈ writes → reg ∈ instr.vwrites) :
    (k.next instr).Aligned (r.setAll writes) := by
  have kept : ∀ entry ∈ (if instr.swrites.any fun reg => reg == execReg || reg == execReg + 1 then []
      else k.aligned.filter fun entry => !instr.vwrites.contains entry.1), entry.2 ∣ 2 ^ 32 ∧ entry.1 ∉ k.vloading ∧
      entry.1 ∉ k.dloading ∧ ∀ lane : Fin 64, (r.setAll writes).exec[lane] = true →
        entry.2 ∣ ((r.setAll writes).vgpr entry.1)[lane].toNat := by
    intro entry member
    split at member
    · cases member
    rename_i quiet
    simp only [List.any_eq_true, Bool.or_eq_true, beq_iff_eq, not_exists, not_and, not_or] at quiet
    simp only [List.mem_filter, Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not] at member
    rw [exec_kept (fun value inside => (quiet _ (scalars _ _ inside)).1 rfl) fun value inside =>
      (quiet _ (scalars _ _ inside)).2 rfl, Regs.setAll_vgpr _ _ _ fun mask value inside => member.2 (vectors _ _ _ inside)]
    exact aligned.each entry member.1
  refine ⟨?_, fun entry member => ?_⟩
  · change execReg ∉ (k.write instr).loading ∧ execReg + 1 ∉ (k.write instr).loading
    rw [write_loading]; exact aligned.free
  unfold Known.next at member
  dsimp only at member
  split at member
  · rename_i new result
    split at member
    · exact kept entry member
    rename_i free
    rcases List.mem_cons.mp member with rfl | member
    · obtain ⟨word, value, effect', lanes⟩ := result_sound holds aligned result pc
      cases effect.symm.trans effect'
      simp only [Bool.or_eq_true, List.contains_eq_mem, decide_eq_true_eq, not_or] at free
      refine ⟨word, free.1, free.2, fun lane on => ?_⟩
      have on : r.exec[lane] = true := on
      have here : ((r.setAll [.v entry.1 r.exec (Vector.ofFn value)]).vgpr entry.1)[lane] = value lane := by
        simp only [Regs.setAll, List.foldl_cons, List.foldl_nil, Regs.set, Function.update_self, mergeLanes]
        simp [show r.exec[lane.val] = true from on]
      rw [here]; exact lanes lane on
    · exact kept entry member
  · exact kept entry member

/-- The registers of the outstanding operations are listed. -/
structure Outstanding (k : Known) (vm lgkm : List Pending) : Prop where
  scalar : ∀ op ∈ lgkm, ∀ reg ∈ op.sregs, reg ∈ k.loading
  vector : ∀ op ∈ lgkm, ∀ reg ∈ op.vregs, reg ∈ k.dloading
  buffer : ∀ op ∈ vm, ∀ reg ∈ op.vregs, reg ∈ k.vloading

theorem plain_effect {instr : Instr} (plain : Known.plain instr = true) (r : Regs) (next : Nat) :
    ∃ writes, instr.effect r next = .regs writes next ∧
      (∀ reg value, .s reg value ∈ writes → reg ∈ instr.swrites) ∧
      ∀ reg mask value, .v reg mask value ∈ writes → reg ∈ instr.vwrites := by
  cases instr <;> first
    | exact absurd (show false = true from plain) Bool.false_ne_true
    | (refine ⟨_, rfl, ?_, ?_⟩
       · intro reg value member; simp_all [writeS64]; try tauto
       · intro reg mask value member; simp_all [writeS64]; try tauto)

theorem fits_sound {k : Known} {r : Regs} (aligned : k.Aligned r) {align : Nat} {addr : VReg} {offsets : Option Nat}
    (fits : k.fits align addr offsets = true) (lane : Fin 64) (on : r.exec[lane] = true) :
    ∀ offset ∈ offsets, ((r.vgpr addr)[lane].toNat + offset) % align = 0 := by
  intro offset member
  cases member
  simp only [Known.fits, Bool.and_eq_true, beq_iff_eq] at fits
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add ((Nat.dvd_of_mod_eq_zero fits.1).trans ((aligned.alignment addr).2 lane on))
    (Nat.dvd_of_mod_eq_zero fits.2))

theorem memory_free {k : Known} {instr : Instr} {queue : Queue} {regs : List SReg} (memory : k.memory? instr = some (queue, regs)) :
    ∀ reg ∈ regs, reg < execReg := by
  unfold Known.memory? at memory
  split at memory
  · split at memory
    · cases memory
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨index, small, rfl⟩
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left small _) ‹_›
    · cases memory
  all_goals first
    | (split at memory <;> cases memory; exact fun _ member => (nomatch member))
    | (cases memory; exact fun _ member => (nomatch member))
    | cases memory

theorem memory_effect {k : Known} {r : Regs} (holds : k.Holds r) (aligned : k.Aligned r) {instr : Instr} {queue : Queue}
    {regs : List SReg} (memory : k.memory? instr = some (queue, regs)) (next : Nat) :
    ∃ op, instr.effect r next = .memory queue op ∧ op.spills = [] ∧ (∀ reg ∈ op.vregs, reg ∈ instr.vwrites) ∧
      (queue = .vm ∧ op.sregs = [] ∨ queue = .lgkm ∧ ∀ reg ∈ op.sregs, reg ∈ regs) := by
  have buffered {resource : SReg} (raw : (if k.raw resource then some (Queue.vm, []) else none) = some (queue, regs)) :=
    holds.raw (show k.raw resource = true by by_contra no; simp [no] at raw)
  unfold Known.memory? at memory
  split at memory
  · split at memory
    swap
    · cases memory
    cases memory
    exact ⟨_, rfl, rfl, fun _ member => (nomatch member), .inr ⟨rfl, fun reg member => by simpa [Pending.sregs] using member⟩⟩
  · obtain ⟨buffer, found⟩ := buffered memory
    have known : queue = .vm := by split at memory <;> cases memory; rfl
    subst known
    exact ⟨_, by simp only [Instr.effect, found]; rfl, rfl,
      fun reg member => by simpa [Pending.vregs, Instr.block] using member, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨buffer, found⟩ := buffered memory
    have known : queue = .vm := by split at memory <;> cases memory; rfl
    subst known
    exact ⟨_, by simp only [Instr.effect, found]; rfl, rfl, fun reg member => by simp [Pending.vregs] at member,
      .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨buffer, found⟩ := buffered memory
    have known : queue = .vm := by split at memory <;> cases memory; rfl
    subst known
    exact ⟨_, by simp only [Instr.effect, Regs.locate, found, Option.map_some, Location.issue]; rfl, rfl,
      fun reg member => by simpa [Pending.vregs, Instr.block] using member, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨buffer, found⟩ := buffered memory
    have known : queue = .vm := by split at memory <;> cases memory; rfl
    subst known
    exact ⟨_, by simp only [Instr.effect, Regs.locate, found, Option.map_some, Location.issue]; rfl, rfl,
      fun reg member => by simp [Pending.vregs] at member, .inl ⟨rfl, rfl⟩⟩
  case h_14 align dst addr offsets =>
    split at memory
    swap
    · cases memory
    rename_i fits
    cases memory
    have divides := fits_sound aligned fits
    refine ⟨.vload .lds dst r.exec (offsets.map fun offset =>
      Vector.ofFn fun lane => some ((r.vgpr addr)[lane].toNat + offset)), ?_, rfl,
      fun reg member => by simpa [Pending.vregs, Instr.block] using member, .inr ⟨rfl, fun _ member => (nomatch member)⟩⟩
    simp only [Instr.effect]
    exact ite_eq_left divides
  case h_15 align addr words =>
    split at memory
    swap
    · cases memory
    rename_i fits
    cases memory
    have divides : ∀ lane : Fin 64, r.exec[lane] = true → ∀ word ∈ words.head?,
        ((r.vgpr addr)[lane].toNat + word.2) % align = 0 := fun lane on word member =>
      fits_sound aligned fits lane on word.2 (Option.mem_map_of_mem _ member)
    refine ⟨.store .lds ((List.finRange 64).flatMap fun lane =>
      if r.exec[lane] then words.map fun word => ((r.vgpr addr)[lane].toNat + word.2, (r.vgpr word.1)[lane])
      else []) (align / 4), ?_, rfl, fun reg member => by simp [Pending.vregs] at member,
      .inr ⟨rfl, fun _ member => (nomatch member)⟩⟩
    simp only [Instr.effect]
    exact ite_eq_left divides
  all_goals first
    | (cases memory; exact ⟨_, rfl, rfl, fun reg member => by simpa [Pending.vregs, Instr.block] using member,
        .inr ⟨rfl, fun _ member => (nomatch member)⟩⟩)
    | (cases memory; exact ⟨_, rfl, rfl, fun reg member => by simpa [Pending.vregs, Instr.block] using member, .inl ⟨rfl, rfl⟩⟩)
    | cases memory

theorem low_word (high low : Word) : (high ++ low).extractLsb' 0 32 = low :=
  BitVec.extractLsb'_append_eq_right

theorem high_word (high low : Word) : (high ++ low).extractLsb' 32 32 = high :=
  BitVec.extractLsb'_append_eq_left

theorem Known.Holds.write {k : Known} {r : Regs} (holds : k.Holds r) {instr : Instr} {writes : List RegWrite}
    {next : Nat} (effect : instr.effect r next = .regs writes next)
    (within : ∀ reg value, .s reg value ∈ writes → reg ∈ instr.swrites) :
    (k.write instr).Holds (r.setAll writes) := by
  have rest : (k.drop instr.swrites).Holds (r.setAll writes) :=
    holds.drop fun reg out => Regs.setAll_sgpr _ _ _ fun value member => out (within reg value member)
  unfold Known.write
  dsimp only
  split
  · rename_i dst src
    refine rest.add fun fact found => ?_
    simp only [Instr.effect, Effect.regs.injEq, and_true] at effect
    subst effect
    simpa [Regs.setAll, Regs.set] using holds.source found
  · rename_i dst src
    simp only [Instr.effect, Effect.regs.injEq, and_true] at effect
    subst effect
    refine (rest.add fun fact found => ?_).add fun fact found => ?_
    · have := holds.find found
      simpa [Regs.setAll, Regs.set, writeS64, Regs.ssrc64, Regs.pair, low_word] using this
    · have := holds.find found
      simpa [Regs.setAll, Regs.set, writeS64, Regs.ssrc64, Regs.pair, high_word] using this
  · rename_i dst a mask
    split
    · rename_i same
      subst same
      refine rest.add fun fact found => ?_
      cases found
      simp only [Instr.effect, Effect.regs.injEq, and_true] at effect
      subst effect
      generalize r.ssrc a = x
      simp only [Fact.Holds, Regs.setAll, Regs.set, List.foldl_cons, List.foldl_nil, Function.update_self, Regs.ssrc,
        SOp2.eval]
      apply BitVec.eq_of_toNat_eq
      have small : x.toNat &&& 65535 ≤ 65535 := Nat.and_le_right
      simp only [BitVec.extractLsb'_toNat, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      change (x.toNat &&& 65535) / 2 ^ 16 % 2 ^ 16 = 0
      omega
    · exact rest
  · exact rest

/-- A wave that ends after at most `n` more instructions. -/
structure Good (program : Program) (n : Nat) (w : Wave) : Prop where
  flat : w.flat = []
  vm : ∀ op ∈ w.vm, op.sregs = []
  state : w.status = .done ∧ w.outstanding = [] ∨ w.status ≠ .done ∧ ∃ k, ends program n w.pc k = true ∧
    k.Holds w.regs ∧ k.Aligned w.regs ∧ Outstanding k w.vm w.lgkm

/-- The steps that a wave can still take. -/
def cost (n : Nat) (w : Wave) : Nat :=
  match w.status with
  | .running => 3 * n + w.outstanding.length
  | .barrier => 3 * n + w.outstanding.length + 1
  | .done => 0

theorem outstanding_length (w : Wave) : w.outstanding.length = w.vm.length + w.lgkm.length + w.flat.length := by
  simp [Wave.outstanding, Nat.add_assoc]

/-- What an instruction on a good path does, as the effect of its issue. -/
inductive Fate (program : Program) (n : Nat) (w : Wave) (instr : Instr) (next : Nat) : Prop where
  | exit (effect : instr.effect w.regs next = .exit)
  | regs {writes pc k} (effect : instr.effect w.regs next = .regs writes pc) (goes : ends program n pc k = true)
      (holds : k.Holds (w.regs.setAll writes)) (aligned : k.Aligned (w.regs.setAll writes))
      (loads : Outstanding k w.vm w.lgkm)
  | memory {queue op k} (effect : instr.effect w.regs next = .memory queue op) (calm : op.spills = [])
      (goes : ends program n next k = true) (holds : k.Holds w.regs) (aligned : k.Aligned w.regs)
      (loads : Outstanding k w.vm w.lgkm) (vectors : ∀ reg ∈ op.vregs, if queue = .vm then reg ∈ k.vloading else reg ∈ k.dloading)
      (own : queue = .vm ∧ op.sregs = [] ∨ queue = .lgkm ∧ ∀ reg ∈ op.sregs, reg ∈ k.loading)
  | wait {vm lgkm k} (effect : instr.effect w.regs next = .wait vm lgkm) (goes : ends program n next k = true)
      (holds : k.Holds w.regs) (aligned : k.Aligned w.regs)
      (loads : w.waited vm lgkm → Outstanding k w.vm w.lgkm)
  | barrier {k} (effect : instr.effect w.regs next = .barrier) (goes : ends program n next k = true)
      (holds : k.Holds w.regs) (aligned : k.Aligned w.regs) (loads : Outstanding k w.vm w.lgkm)

theorem waited_known {k : Known} {w : Wave} (holds : k.Holds w.regs) (aligned : k.Aligned w.regs)
    (loads : Outstanding k w.vm w.lgkm) (vm lgkm : Option Nat) :
    (k.waited vm lgkm).Holds w.regs ∧ (k.waited vm lgkm).Aligned w.regs ∧
      (w.waited vm lgkm → Outstanding (k.waited vm lgkm) w.vm w.lgkm) := by
  refine ⟨fun fact member => ⟨(holds fact member).1, ?_⟩, ⟨?_, fun entry member => ?_⟩, fun waited => ?_⟩
  · simp only [Known.waited]
    split
    · exact List.not_mem_nil
    · exact (holds fact member).2
  · simp only [Known.waited]
    split
    · exact ⟨List.not_mem_nil, List.not_mem_nil⟩
    · exact aligned.free
  · obtain ⟨word, first, second, lanes⟩ := aligned.each entry member
    refine ⟨word, ?_, ?_, lanes⟩ <;> simp only [Known.waited] <;> split <;> first | exact List.not_mem_nil | assumption
  · have buffers (zero : vm = some 0) : w.vm = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (waited.1 0 zero))
    have others (zero : lgkm = some 0) : w.lgkm = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (waited.2.1 0 zero))
    refine ⟨fun op member => ?_, fun op member => ?_, fun op member => ?_⟩ <;> simp only [Known.waited] <;> split
    · rename_i zero; rw [others zero] at member; cases member
    · exact loads.scalar op member
    · rename_i zero; rw [others zero] at member; cases member
    · exact loads.vector op member
    · rename_i zero; rw [buffers zero] at member; cases member
    · exact loads.buffer op member

theorem fate {program : Program} {n : Nat} {w : Wave} {k : Known} (goes : ends program (n + 1) w.pc k = true)
    (holds : k.Holds w.regs) (aligned : k.Aligned w.regs) (loads : Outstanding k w.vm w.lgkm) :
    ∃ instr size, program w.pc = some (instr, size) ∧ Fate program n w instr (w.pc + size) := by
  have waits := waited_known holds aligned loads
  unfold ends at goes
  split at goes
  · cases goes
  rename_i instr size fetch
  refine ⟨instr, size, fetch, ?_⟩
  split at goes
  · exact .exit rfl
  · exact .regs rfl goes (by simpa [Regs.setAll] using holds) (by simpa [Regs.setAll] using aligned) loads
  · rename_i cond offset
    rw [Bool.and_eq_true] at goes
    refine .regs (k := k) rfl ?_ (by simpa [Regs.setAll] using holds) (by simpa [Regs.setAll] using aligned) loads
    split
    · exact goes.2
    · exact goes.1
  · exact .wait rfl goes (waits _ _).1 (waits _ _).2.1 (waits _ _).2.2
  · exact .wait rfl goes (waits _ _).1 (waits _ _).2.1 (waits _ _).2.2
  · exact .wait rfl goes (waits _ _).1 (waits _ _).2.1 (waits _ _).2.2
  · exact .barrier rfl goes holds aligned loads
  · split at goes
    · rename_i plain
      obtain ⟨writes, effect, scalars, vectors⟩ := plain_effect plain w.regs (w.pc + size)
      refine .regs effect goes (holds.write effect scalars) (aligned.next holds effect scalars vectors)
        ⟨fun op member reg inside => ?_, loads.vector, loads.buffer⟩
      change reg ∈ (k.write _).loading
      rw [write_loading]; exact loads.scalar op member reg inside
    · split at goes
      · rename_i queue regs memory
        obtain ⟨op, effect, calm, vectors, own⟩ := memory_effect holds aligned memory (w.pc + size)
        refine .memory effect calm goes (fun fact member => ?_) ⟨?_, fun entry member => ?_⟩
          ⟨fun op member reg inside => List.mem_append_right _ (loads.scalar op member reg inside),
            fun op member reg inside => ?_, fun op member reg inside => ?_⟩ (fun reg inside => ?_) ?_
        · simp only [Known.issued, Known.drop, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not] at member
          refine ⟨(holds fact member.1).1, fun inside => ?_⟩
          rcases List.mem_append.mp inside with inside | inside
          · exact member.2 inside
          · exact (holds fact member.1).2 inside
        · have low := memory_free memory
          exact ⟨fun inside => (List.mem_append.mp inside).elim (fun inside => Nat.lt_irrefl _ (low _ inside)) aligned.free.1,
            fun inside => (List.mem_append.mp inside).elim (fun inside => Nat.not_lt.mpr (Nat.le_succ _) (low _ inside))
              aligned.free.2⟩
        · simp only [Known.issued, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not] at member
          obtain ⟨word, first, second, lanes⟩ := aligned.each entry member.1
          refine ⟨word, ?_, ?_, lanes⟩ <;> simp only [Known.issued] <;> split
          · exact fun inside => (List.mem_append.mp inside).elim member.2 first
          · exact first
          · exact second
          · exact fun inside => (List.mem_append.mp inside).elim member.2 second
        · simp only [Known.issued]
          split
          · exact loads.vector op member reg inside
          · exact List.mem_append_right _ (loads.vector op member reg inside)
        · simp only [Known.issued]
          split
          · exact List.mem_append_right _ (loads.buffer op member reg inside)
          · exact loads.buffer op member reg inside
        · simp only [Known.issued]
          split <;> exact List.mem_append_left _ (vectors reg inside)
        · rcases own with own | ⟨isLgkm, own⟩
          · exact .inl own
          · exact .inr ⟨isLgkm, fun reg inside => List.mem_append_left _ (own reg inside)⟩
      · cases goes

open Machine in
theorem Good.issue {program : Program} {n : Nat} {w w' : Wave} (good : Good program n w)
    (issue : Issue program w w') : ∃ n', Good program n' w' ∧ cost n' w' < cost n w := by
  have running : w.status = .running := by cases issue <;> assumption
  obtain ⟨-, k, goes, holds, aligned, loads⟩ := good.state.resolve_left fun done => by rw [running] at done; cases done.1
  cases n with
  | zero => cases goes
  | succ n =>
  obtain ⟨instr, size, fetch, fate⟩ := fate goes holds aligned loads
  have flat := good.flat
  cases issue with
  | regs _ fetch' effect =>
    cases fetch.symm.trans fetch'
    cases fate with
    | regs effect' goes holds aligned loads =>
      cases effect'.symm.trans effect
      refine ⟨n, ⟨flat, good.vm, .inr ⟨by simp [running], _, goes, holds, aligned, loads⟩⟩, ?_⟩
      simp only [cost, running, outstanding_length]; omega
    | _ effect' => cases effect'.symm.trans effect
  | @memory _ _ queue op _ fetch' effect =>
    cases fetch.symm.trans fetch'
    cases fate with
    | memory effect' calm goes holds aligned loads vectors own =>
      cases effect'.symm.trans effect
      rcases own with ⟨rfl, none⟩ | ⟨rfl, own⟩
      · refine ⟨n, ⟨flat, fun op' member => ?_, .inr ⟨by simp [running, Wave.enqueue], _, goes, ?_, ?_,
          loads.scalar, loads.vector, fun op' member => ?_⟩⟩, ?_⟩
        · rcases List.mem_append.mp member with member | member
          · exact good.vm op' member
          · rw [List.mem_singleton.mp member]; exact none
        · simpa [Wave.enqueue, calm, Regs.setAll] using holds
        · simpa [Wave.enqueue, calm, Regs.setAll] using aligned
        · rcases List.mem_append.mp member with member | member
          · exact loads.buffer op' member
          · rw [List.mem_singleton.mp member]; exact fun reg inside => by simpa using vectors reg inside
        · simp only [cost, running, outstanding_length, Wave.enqueue, List.length_append, List.length_singleton]; omega
      · refine ⟨n, ⟨flat, good.vm, .inr ⟨by simp [running, Wave.enqueue], _, goes, ?_, ?_,
          fun op' member => ?_, fun op' member => ?_, loads.buffer⟩⟩, ?_⟩
        · simpa [Wave.enqueue, calm, Regs.setAll] using holds
        · simpa [Wave.enqueue, calm, Regs.setAll] using aligned
        · rcases List.mem_append.mp member with member | member
          · exact loads.scalar op' member
          · rw [List.mem_singleton.mp member]; exact own
        · rcases List.mem_append.mp member with member | member
          · exact loads.vector op' member
          · rw [List.mem_singleton.mp member]; exact fun reg inside => by simpa using vectors reg inside
        · simp only [cost, running, outstanding_length, Wave.enqueue, List.length_append, List.length_singleton]; omega
    | _ effect' => cases effect'.symm.trans effect
  | wait _ fetch' effect waited =>
    cases fetch.symm.trans fetch'
    cases fate with
    | wait effect' goes holds aligned loads =>
      cases effect'.symm.trans effect
      refine ⟨n, ⟨flat, good.vm, .inr ⟨by simp [running], _, goes, holds, aligned, loads waited⟩⟩, ?_⟩
      simp only [cost, running, outstanding_length]; omega
    | _ effect' => cases effect'.symm.trans effect
  | barrier _ fetch' effect =>
    cases fetch.symm.trans fetch'
    cases fate with
    | barrier effect' goes holds aligned loads =>
      refine ⟨n, ⟨flat, good.vm, .inr ⟨by simp, _, goes, holds, aligned, loads⟩⟩, ?_⟩
      simp only [cost, running, outstanding_length]; omega
    | _ effect' => cases effect'.symm.trans effect
  | exit _ _ _ idle =>
    exact ⟨n, ⟨flat, good.vm, .inl ⟨rfl, idle⟩⟩, by simp only [cost, running]; omega⟩

/-- A wave with nothing outstanding can issue. -/
theorem Good.issues {program : Program} {n : Nat} {w : Wave} (good : Good program n w)
    (running : w.status = .running) (idle : w.outstanding = []) : ∃ w', Machine.Issue program w w' := by
  obtain ⟨-, k, goes, holds, aligned, loads⟩ := good.state.resolve_left fun done => by rw [running] at done; cases done.1
  cases n with
  | zero => cases goes
  | succ n =>
  obtain ⟨instr, size, fetch, fate⟩ := fate goes holds aligned loads
  cases fate with
  | exit effect => exact ⟨_, .exit running fetch effect idle⟩
  | regs effect => exact ⟨_, .regs running fetch effect⟩
  | memory effect => exact ⟨_, .memory running fetch effect⟩
  | barrier effect => exact ⟨_, .barrier running fetch effect⟩
  | wait effect =>
    simp only [Wave.outstanding, List.append_eq_nil_iff] at idle
    exact ⟨_, .wait running fetch effect ⟨by simp [idle.1.1], by simp [idle.1.2], fun _ _ => idle.2⟩⟩

/-- A completion writes no register that a fact is about, whatever it reads. -/
theorem Good.complete {program : Program} {n : Nat} {w rest : Wave} (good : Good program n w) {op : Pending}
    (views : Nat → Fin 64 → Memory) (same : rest.regs = w.regs ∧ rest.pc = w.pc ∧ rest.status = w.status)
    (flat : rest.flat = []) (vm : ∀ op ∈ rest.vm, op ∈ w.vm) (lgkm : ∀ op ∈ rest.lgkm, op ∈ w.lgkm)
    (member : op ∈ w.vm ∨ op ∈ w.lgkm) (fewer : rest.outstanding.length + 1 = w.outstanding.length) :
    ∃ n', Good program n' { rest with regs := rest.regs.setAll (op.loaded views) } ∧
      cost n' { rest with regs := rest.regs.setAll (op.loaded views) } < cost n w := by
  obtain ⟨regs, pc, status⟩ := same
  rcases good.state with ⟨-, idle⟩ | ⟨alive, k, goes, holds, aligned, loads⟩
  · rw [idle] at fewer; simp at fewer
  refine ⟨n, ⟨flat, fun op inside => good.vm op (vm op inside), .inr ⟨by simpa [status] using alive, k, by simpa [pc] using goes,
    fun fact inside => ?_, ⟨aligned.free, fun entry inside => ?_⟩, fun op inside => loads.scalar op (lgkm op inside),
    fun op inside => loads.vector op (lgkm op inside), fun op inside => loads.buffer op (vm op inside)⟩⟩, ?_⟩
  · refine ⟨?_, (holds fact inside).2⟩
    have kept : (rest.regs.setAll (op.loaded views)).sgpr fact.1 = rest.regs.sgpr fact.1 :=
      Regs.setAll_sgpr _ _ _ fun value writes => by
        have dst : fact.1 ∈ op.sregs := Pending.loaded_dst writes
        rcases member with member | member
        · rw [good.vm op member] at dst; cases dst
        · exact (holds fact inside).2 (loads.scalar op member _ dst)
    dsimp only
    rw [kept, regs]
    exact (holds fact inside).1
  · obtain ⟨word, first, second, lanes⟩ := aligned.each entry inside
    have vector : ((rest.regs.setAll (op.loaded views)).vgpr entry.1) = rest.regs.vgpr entry.1 :=
      Regs.setAll_vgpr _ _ _ fun mask value writes => by
        have dst : entry.1 ∈ op.vregs := Pending.loaded_dst writes
        rcases member with member | member
        · exact first (loads.buffer op member _ dst)
        · exact second (loads.vector op member _ dst)
    have scalar (reg : SReg) (free : reg ∉ k.loading) (value : Word) : .s reg value ∉ op.loaded views := fun writes => by
      have dst : reg ∈ op.sregs := Pending.loaded_dst writes
      rcases member with member | member
      · rw [good.vm op member] at dst; cases dst
      · exact free (loads.scalar op member _ dst)
    refine ⟨word, first, second, fun lane on => ?_⟩
    dsimp only at on ⊢
    rw [exec_kept (scalar _ aligned.free.1) (scalar _ aligned.free.2), regs] at on
    rw [vector, regs]
    exact lanes lane on
  · have length : ({ rest with regs := rest.regs.setAll (op.loaded views) } : Wave).outstanding.length =
        rest.outstanding.length := rfl
    unfold cost
    rw [length, show ({ rest with regs := rest.regs.setAll (op.loaded views) } : Wave).status = w.status from status]
    cases state : w.status with
    | done => exact absurd state alive
    | _ => dsimp only; omega

/-! ### The machine -/

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}

open Machine in
theorem step_good [Fintype Group] {m m' : Machine Group waves} {n : Group → Fin waves → Nat}
    (good : ∀ g i, Good program (n g i) (m.wave g i)) (step : Step program m m') :
    ∃ n' : Group → Fin waves → Nat, (∀ g i, Good program (n' g i) (m'.wave g i)) ∧
      ∑ g, ∑ i, cost (n' g i) (m'.wave g i) < ∑ g, ∑ i, cost (n g i) (m.wave g i) := by
  -- One wave changes.
  have one (g : Group) (i : Fin waves) (w : Wave) (sameWaves : m'.wave = (m.setWave g i w).wave)
      (better : ∃ k, Good program k w ∧ cost k w < cost (n g i) (m.wave g i)) :
      ∃ n' : Group → Fin waves → Nat, (∀ g i, Good program (n' g i) (m'.wave g i)) ∧
        ∑ g, ∑ i, cost (n' g i) (m'.wave g i) < ∑ g, ∑ i, cost (n g i) (m.wave g i) := by
    obtain ⟨k, fine, less⟩ := better
    have here : ∀ h j, (if (h, j) = (g, i) then k else n h j, m'.wave h j) =
        if (h, j) = (g, i) then (k, w) else (n h j, m.wave h j) := by
      intro h j
      rw [sameWaves]
      by_cases same : (h, j) = (g, i)
      · cases same; simp [setWave]
      · rw [ite_eq_right same, ite_eq_right same]
        congr 1
        simp only [setWave]
        by_cases group : h = g
        · subst group
          rw [Function.update_self, Function.update_of_ne fun wave => same (by rw [wave])]
        · rw [Function.update_of_ne group]
    have value (h j) : (if (h, j) = (g, i) then k else n h j) = (if (h, j) = (g, i) then (k, w) else (n h j, m.wave h j)).1 :=
      congrArg Prod.fst (here h j)
    have wave (h j) : m'.wave h j = (if (h, j) = (g, i) then (k, w) else (n h j, m.wave h j)).2 :=
      congrArg Prod.snd (here h j)
    refine ⟨fun h j => if (h, j) = (g, i) then k else n h j, fun h j => ?_, ?_⟩
    · dsimp only
      rw [value, wave]
      split
      · exact fine
      · exact good h j
    · simp only [← Finset.sum_product', Finset.univ_product_univ]
      refine Finset.sum_lt_sum (fun x _ => ?_) ⟨(g, i), Finset.mem_univ _, ?_⟩
      · obtain ⟨h, j⟩ := x
        dsimp only
        rw [value, wave]
        split
        · rename_i same; cases same; exact less.le
        · exact Nat.le_refl _
      · dsimp only
        rw [value, wave, ite_eq_left rfl]; exact less
  cases step with
  | issue g i issue => exact one g i _ rfl ((good g i).issue issue)
  | @completeVm g i op rest result head allowed =>
    refine one g i _ rfl ((good g i).complete (rest := { m.wave g i with vm := rest }) result.views ⟨rfl, rfl, rfl⟩ (good g i).flat
      (fun op inside => by rw [head]; exact List.mem_cons_of_mem _ inside) (fun _ => id)
      (.inl (by rw [head]; exact List.mem_cons_self)) ?_)
    simp only [outstanding_length, head, List.length_cons]; omega
  | @completeLgkm g i before op after result member first allowed =>
    refine one g i _ rfl ((good g i).complete (rest := { m.wave g i with lgkm := before ++ after }) result.views ⟨rfl, rfl, rfl⟩ (good g i).flat
      (fun _ => id) (fun op inside => by rw [member]; simp at inside ⊢; tauto)
      (.inr (by rw [member]; simp)) ?_)
    simp only [outstanding_length, member, List.length_append, List.length_cons]; omega
  | completeFlat g i member allowed =>
    rw [(good g i).flat] at member; simp at member
  | release g waiting arrived =>
    refine ⟨n, fun h j => ?_, ?_⟩
    · by_cases group : h = g
      · subst group
        simp only [openBarrier, Function.update_self]
        split
        · obtain ⟨flat, vm, state⟩ := good h j
          exact ⟨flat, vm, .inr ⟨by simp, (state.resolve_left fun done => by simp_all).2⟩⟩
        · exact good h j
      · simpa only [openBarrier, Function.update_of_ne group] using good h j
    · have each (h j) : cost (n h j) ((m.openBarrier g).wave h j) ≤ cost (n h j) (m.wave h j) ∧
          (h = g → (m.wave h j).status = .barrier → cost (n h j) ((m.openBarrier g).wave h j) < cost (n h j) (m.wave h j)) := by
        by_cases group : h = g
        · subst group
          simp only [openBarrier, Function.update_self]
          split
          · rename_i state
            have : cost (n h j) { m.wave h j with status := .running } < cost (n h j) (m.wave h j) := by
              simp only [cost, state]
              exact Nat.lt_succ_self _
            exact ⟨this.le, fun _ _ => this⟩
          · rename_i other
            exact ⟨Nat.le_refl _, fun _ state => absurd state other⟩
        · simp only [openBarrier, Function.update_of_ne group]
          exact ⟨Nat.le_refl _, fun same => absurd same group⟩
      obtain ⟨i, state⟩ := waiting
      simp only [← Finset.sum_product', Finset.univ_product_univ]
      exact Finset.sum_lt_sum (fun x _ => (each x.1 x.2).1) ⟨(g, i), Finset.mem_univ _, (each g i).2 rfl state⟩

open Machine in
theorem good_progress {m : Machine Group waves} {n : Group → Fin waves → Nat}
    (good : ∀ g i, Good program (n g i) (m.wave g i)) (unfinished : ¬m.Finished) : ∃ m', m.Step program m' := by
  have drain (g i) (some : (m.wave g i).outstanding ≠ []) : ∃ m', m.Step program m' := by
    cases hv : (m.wave g i).vm with
    | cons op rest => exact ⟨_, .completeVm g i hv (m.allows_coherent g op)⟩
    | nil =>
      cases hl : (m.wave g i).lgkm with
      | cons op rest => exact ⟨_, .completeLgkm g i (before := []) hl (.inr (by simp)) (m.allows_coherent g op)⟩
      | nil => exact absurd (by simp [Wave.outstanding, hv, hl, (good g i).flat]) some
  simp only [Finished, not_forall] at unfinished
  obtain ⟨g, i, unfinished⟩ := unfinished
  by_cases run : ∃ j, (m.wave g j).status = .running
  · obtain ⟨j, running⟩ := run
    by_cases idle : (m.wave g j).outstanding = []
    · obtain ⟨w, issue⟩ := (good g j).issues running idle
      exact ⟨_, .issue g j issue⟩
    · exact drain g j idle
  · have waiting : (m.wave g i).status = .barrier := by
      cases h : (m.wave g i).status with
      | running => exact absurd ⟨i, h⟩ run
      | barrier => rfl
      | done => exact absurd h unfinished
    exact ⟨_, .release g ⟨i, waiting⟩ fun j running => run ⟨j, running⟩⟩

/-- **Termination.** If the path from every wave's start is good, all executions end within one bound, and every
reachable state can go on to one in which all waves have ended. -/
theorem terminates [Fintype Group] {start : Machine Group waves} {fuel : Nat} (launched : start.Launched)
    (entry : ∀ g i, (start.wave g i).status = .done ∨ ends program fuel (start.wave g i).pc {} = true) :
    (∃ bound, ∀ (run : Nat → Machine Group waves) (steps : Nat), run 0 = start →
      (∀ k < steps, (run k).Step program (run (k + 1))) → steps ≤ bound) ∧
    ∀ m, Machine.Reachable program start m → (¬m.Finished → ∃ m', m.Step program m') ∧
      ∃ m', Machine.Reachable program m m' ∧ m'.Finished := by
  have first (g i) : Good program fuel (start.wave g i) := by
    have idle := launched.idle g i
    have parts := idle
    simp only [Wave.outstanding, List.append_eq_nil_iff] at parts
    refine ⟨parts.2, by simp [parts.1.1], ?_⟩
    by_cases done : (start.wave g i).status = .done
    · exact .inl ⟨done, idle⟩
    · exact .inr ⟨done, _, (entry g i).resolve_left done, fun _ member => (nomatch member),
      ⟨⟨List.not_mem_nil, List.not_mem_nil⟩, fun _ member => (nomatch member)⟩,
      by simp [parts.1.2], by simp [parts.1.2], by simp [parts.1.1]⟩
  have bounded (run : Nat → Machine Group waves) (steps : Nat) (begin : run 0 = start)
      (each : ∀ k < steps, (run k).Step program (run (k + 1))) : ∀ k ≤ steps, ∃ n : Group → Fin waves → Nat,
        (∀ g i, Good program (n g i) ((run k).wave g i)) ∧
          ∑ g, ∑ i, cost (n g i) ((run k).wave g i) + k ≤ ∑ g, ∑ i, cost fuel (start.wave g i) := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨fun _ _ => fuel, by rw [begin]; exact first, by rw [begin]; exact Nat.le_refl _⟩
    | succ k ih =>
      intro small
      obtain ⟨n, good, spent⟩ := ih (by omega)
      obtain ⟨n', good', less⟩ := step_good good (each k small)
      exact ⟨n', good', by omega⟩
  have ending (run : Nat → Machine Group waves) (steps : Nat) (begin : run 0 = start)
      (each : ∀ k < steps, (run k).Step program (run (k + 1))) :
      steps ≤ ∑ g, ∑ i, cost fuel (start.wave g i) := by
    obtain ⟨_, -, spent⟩ := bounded run steps begin each steps (Nat.le_refl _)
    omega
  have progress (m) (reachable : Machine.Reachable program start m) (unfinished : ¬m.Finished) :
      ∃ m', m.Step program m' := by
    obtain ⟨count, steps⟩ := Machine.Steps.of_reachable reachable
    obtain ⟨run, begin, last, each⟩ := steps.exists_run
    obtain ⟨n, good, -⟩ := bounded run count begin each count (Nat.le_refl _)
    exact good_progress (last ▸ good) unfinished
  exact ⟨⟨_, ending⟩, fun m reachable => ⟨progress m reachable, Machine.finishes_of_bound progress ending reachable⟩⟩

end AMDGPU.Lowering.Termination
