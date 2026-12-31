import AMDGPU.Reconstruct.Loads
import AMDGPU.Reconstruct.Refute
import AMDGPU.Semantics.MachineBehaviour

/-!
Termination of a program without conditional branches, whatever memory holds. No condition on the launch
is needed: races, faults of addresses and stores to the arguments cannot change which instructions a wave
issues. What can stop a wave is an instruction without a meaning, here a buffer resource that is not raw.
`Ends` follows the path of the program and what is known of scalar registers on it.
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

/-- The memory operations that no address can make undefined, and what they load into scalar registers. -/
def memory? (k : Known) : Instr → Option (List SReg)
  | .sload count dst _ _ => some ((List.range count).map (dst + ·))
  | .bufferLoad _ _ _ resource _ | .bufferStore _ _ resource _ => if k.raw resource then some [] else none
  | .load _ _ (.buffer _ resource _) | .store _ _ (.buffer _ resource _) => if k.raw resource then some [] else none
  | .load _ _ (.lds ..) | .store _ _ (.lds ..) | .dsRead32 .. | .dsWrite64 .. => some []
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
      | .waitcnt _ true | .waitLgkm 0 | .waitBoth _ 0 => ends program n (pc + size) { k with loading := [] }
      | .barrier | .waitcnt .. | .waitLgkm _ | .waitBoth .. => ends program n (pc + size) k
      | instr => if Known.plain instr then ends program n (pc + size) (k.write instr) else
          match k.memory? instr with
          | some regs => ends program n (pc + size) { k.drop regs with loading := regs ++ k.loading }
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
  exact ⟨_, by unfold Regs.buffer?; exact ite_eq_left ⟨one, three⟩⟩

theorem plain_effect {instr : Instr} (plain : Known.plain instr = true) (r : Regs) (next : Nat) :
    ∃ writes, instr.effect r next = .regs writes next ∧
      ∀ reg value, .s reg value ∈ writes → reg ∈ instr.swrites := by
  cases instr <;> first
    | exact absurd (show false = true from plain) Bool.false_ne_true
    | (refine ⟨_, rfl, ?_⟩; intro reg value member; simp_all [writeS64]; try tauto)

theorem memory_effect {k : Known} {r : Regs} (holds : k.Holds r) {instr : Instr} {regs : List SReg}
    (memory : k.memory? instr = some regs) (next : Nat) :
    ∃ queue op, instr.effect r next = .memory queue op ∧ op.spills = [] ∧
      (queue = .vm ∧ op.sregs = [] ∨ queue = .lgkm ∧ ∀ reg ∈ op.sregs, reg ∈ regs) := by
  have buffered {resource : SReg} (raw : (if k.raw resource then some [] else none) = some regs) :=
    holds.raw (show k.raw resource = true by by_contra no; simp [no] at raw)
  unfold Known.memory? at memory
  split at memory
  · cases memory
    exact ⟨_, _, rfl, rfl, .inr ⟨rfl, fun reg member => by simpa [Pending.sregs] using member⟩⟩
  · obtain ⟨buffer, found⟩ := buffered memory
    refine ⟨_, _, by simp only [Instr.effect, found]; rfl, ?_, .inl ⟨rfl, ?_⟩⟩ <;> rfl
  · obtain ⟨buffer, found⟩ := buffered memory
    refine ⟨_, _, by simp only [Instr.effect, found]; rfl, ?_, .inl ⟨rfl, ?_⟩⟩ <;> rfl
  · obtain ⟨buffer, found⟩ := buffered memory
    refine ⟨_, _, by simp only [Instr.effect, Regs.locate, found, Option.map_some, Location.issue]; rfl, ?_,
      .inl ⟨rfl, ?_⟩⟩ <;> rfl
  · obtain ⟨buffer, found⟩ := buffered memory
    refine ⟨_, _, by simp only [Instr.effect, Regs.locate, found, Option.map_some, Location.issue]; rfl, ?_,
      .inl ⟨rfl, ?_⟩⟩ <;> rfl
  all_goals first
    | (cases memory; exact ⟨_, _, rfl, rfl, .inr ⟨rfl, fun _ member => nomatch member⟩⟩)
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
    k.Holds w.regs ∧ ∀ op ∈ w.lgkm, ∀ reg ∈ op.sregs, reg ∈ k.loading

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
      (holds : k.Holds (w.regs.setAll writes)) (loads : ∀ op ∈ w.lgkm, ∀ reg ∈ op.sregs, reg ∈ k.loading)
  | memory {queue op k} (effect : instr.effect w.regs next = .memory queue op) (calm : op.spills = [])
      (goes : ends program n next k = true) (holds : k.Holds w.regs)
      (loads : ∀ op ∈ w.lgkm, ∀ reg ∈ op.sregs, reg ∈ k.loading)
      (own : queue = .vm ∧ op.sregs = [] ∨ queue = .lgkm ∧ ∀ reg ∈ op.sregs, reg ∈ k.loading)
  | wait {vm lgkm k} (effect : instr.effect w.regs next = .wait vm lgkm) (goes : ends program n next k = true)
      (holds : k.Holds w.regs)
      (loads : lgkm = some 0 ∨ ∀ op ∈ w.lgkm, ∀ reg ∈ op.sregs, reg ∈ k.loading)
  | barrier {k} (effect : instr.effect w.regs next = .barrier) (goes : ends program n next k = true)
      (holds : k.Holds w.regs) (loads : ∀ op ∈ w.lgkm, ∀ reg ∈ op.sregs, reg ∈ k.loading)

theorem fate {program : Program} {n : Nat} {w : Wave} {k : Known} (goes : ends program (n + 1) w.pc k = true)
    (holds : k.Holds w.regs) (loads : ∀ op ∈ w.lgkm, ∀ reg ∈ op.sregs, reg ∈ k.loading) :
    ∃ instr size, program w.pc = some (instr, size) ∧ Fate program n w instr (w.pc + size) := by
  have empty : ({ k with loading := [] } : Known).Holds w.regs := fun fact member =>
    ⟨(holds fact member).1, List.not_mem_nil⟩
  unfold ends at goes
  split at goes
  · cases goes
  rename_i instr size fetch
  refine ⟨instr, size, fetch, ?_⟩
  split at goes
  · exact .exit rfl
  · exact .regs rfl goes (by simpa [Regs.setAll] using holds) loads
  · exact .wait rfl goes empty (.inl rfl)
  · exact .wait rfl goes empty (.inl rfl)
  · exact .wait rfl goes empty (.inl rfl)
  · exact .barrier rfl goes holds loads
  · exact .wait rfl goes holds (.inr loads)
  · exact .wait rfl goes holds (.inr loads)
  · exact .wait rfl goes holds (.inr loads)
  · split at goes
    · rename_i plain
      obtain ⟨writes, effect, within⟩ := plain_effect plain w.regs (w.pc + size)
      refine .regs effect goes (holds.write effect within) fun op member reg inside => ?_
      have same : (k.write instr).loading = k.loading := by
        have add (k : Known) (reg : SReg) (fact : Option Fact) : (k.add reg fact).loading = k.loading := by
          unfold Known.add; repeat' split
          all_goals rfl
        unfold Known.write
        dsimp only
        repeat' split
        all_goals simp only [add, Known.drop]
      rw [same]; exact loads op member reg inside
    · split at goes
      · rename_i regs memory
        obtain ⟨queue, op, effect, calm, own⟩ := memory_effect holds memory (w.pc + size)
        refine .memory effect calm goes (fun fact member => ?_)
          (fun op member reg inside => List.mem_append_right _ (loads op member reg inside)) ?_
        · simp only [Known.drop, List.mem_filter, Bool.not_eq_true', List.contains_eq_mem,
            decide_eq_false_iff_not] at member
          refine ⟨(holds fact member.1).1, fun inside => ?_⟩
          rcases List.mem_append.mp inside with inside | inside
          · exact member.2 inside
          · exact (holds fact member.1).2 inside
        · rcases own with own | ⟨isLgkm, own⟩
          · exact .inl own
          · exact .inr ⟨isLgkm, fun reg inside => List.mem_append_left _ (own reg inside)⟩
      · cases goes

open Machine in
theorem Good.issue {program : Program} {n : Nat} {w w' : Wave} (good : Good program n w)
    (issue : Issue program w w') : ∃ n', Good program n' w' ∧ cost n' w' < cost n w := by
  have running : w.status = .running := by cases issue <;> assumption
  obtain ⟨-, k, goes, holds, loads⟩ := good.state.resolve_left fun done => by rw [running] at done; cases done.1
  cases n with
  | zero => cases goes
  | succ n =>
  obtain ⟨instr, size, fetch, fate⟩ := fate goes holds loads
  have flat := good.flat
  cases issue with
  | regs _ fetch' effect =>
    cases fetch.symm.trans fetch'
    cases fate with
    | regs effect' goes holds loads =>
      cases effect'.symm.trans effect
      refine ⟨n, ⟨flat, good.vm, .inr ⟨by simp [running], _, goes, holds, loads⟩⟩, ?_⟩
      simp only [cost, running, outstanding_length]; omega
    | _ effect' => cases effect'.symm.trans effect
  | @memory _ _ queue op _ fetch' effect =>
    cases fetch.symm.trans fetch'
    cases fate with
    | memory effect' calm goes holds loads own =>
      cases effect'.symm.trans effect
      rcases own with ⟨rfl, none⟩ | ⟨rfl, own⟩
      · refine ⟨n, ⟨flat, fun op' member => ?_, .inr ⟨by simp [running, Wave.enqueue], _, goes, ?_, loads⟩⟩, ?_⟩
        · rcases List.mem_append.mp member with member | member
          · exact good.vm op' member
          · rw [List.mem_singleton.mp member]; exact none
        · simpa [Wave.enqueue, calm, Regs.setAll] using holds
        · simp only [cost, running, outstanding_length, Wave.enqueue, List.length_append, List.length_singleton]; omega
      · refine ⟨n, ⟨flat, good.vm, .inr ⟨by simp [running, Wave.enqueue], _, goes, ?_, fun op' member => ?_⟩⟩, ?_⟩
        · simpa [Wave.enqueue, calm, Regs.setAll] using holds
        · rcases List.mem_append.mp member with member | member
          · exact loads op' member
          · rw [List.mem_singleton.mp member]; exact own
        · simp only [cost, running, outstanding_length, Wave.enqueue, List.length_append, List.length_singleton]; omega
    | _ effect' => cases effect'.symm.trans effect
  | wait _ fetch' effect waited =>
    cases fetch.symm.trans fetch'
    cases fate with
    | wait effect' goes holds loads =>
      cases effect'.symm.trans effect
      refine ⟨n, ⟨flat, good.vm, .inr ⟨by simp [running], _, goes, holds, ?_⟩⟩, ?_⟩
      · rcases loads with rfl | loads
        · have : w.lgkm = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp (waited.2.1 0 rfl))
          simp [this]
        · exact loads
      · simp only [cost, running, outstanding_length]; omega
    | _ effect' => cases effect'.symm.trans effect
  | barrier _ fetch' effect =>
    cases fetch.symm.trans fetch'
    cases fate with
    | barrier effect' goes holds loads =>
      refine ⟨n, ⟨flat, good.vm, .inr ⟨by simp, _, goes, holds, loads⟩⟩, ?_⟩
      simp only [cost, running, outstanding_length]; omega
    | _ effect' => cases effect'.symm.trans effect
  | exit _ _ _ idle =>
    exact ⟨n, ⟨flat, good.vm, .inl ⟨rfl, idle⟩⟩, by simp only [cost, running]; omega⟩

/-- A wave with nothing outstanding can issue. -/
theorem Good.issues {program : Program} {n : Nat} {w : Wave} (good : Good program n w)
    (running : w.status = .running) (idle : w.outstanding = []) : ∃ w', Machine.Issue program w w' := by
  obtain ⟨-, k, goes, holds, loads⟩ := good.state.resolve_left fun done => by rw [running] at done; cases done.1
  cases n with
  | zero => cases goes
  | succ n =>
  obtain ⟨instr, size, fetch, fate⟩ := fate goes holds loads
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
  rcases good.state with ⟨-, idle⟩ | ⟨alive, k, goes, holds, loads⟩
  · rw [idle] at fewer; simp at fewer
  refine ⟨n, ⟨flat, fun op inside => good.vm op (vm op inside), .inr ⟨by simpa [status] using alive, k, by simpa [pc] using goes,
    fun fact inside => ?_, fun op inside => loads op (lgkm op inside)⟩⟩, ?_⟩
  · refine ⟨?_, (holds fact inside).2⟩
    have kept : (rest.regs.setAll (op.loaded views)).sgpr fact.1 = rest.regs.sgpr fact.1 :=
      Regs.setAll_sgpr _ _ _ fun value writes => by
        have dst : fact.1 ∈ op.sregs := Pending.loaded_dst writes
        rcases member with member | member
        · rw [good.vm op member] at dst; cases dst
        · exact (holds fact inside).2 (loads op member _ dst)
    dsimp only
    rw [kept, regs]
    exact (holds fact inside).1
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
    · exact .inr ⟨done, _, (entry g i).resolve_left done, fun _ member => (nomatch member), by simp [parts.1.2]⟩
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
