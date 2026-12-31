import AMDGPU.Reconstruct.JointCases

/-! Test programs in which two waves store to one LDS cell of any width. They correspond to no kernel. -/

namespace AMDGPU.Plan.JointCell

/-- A store of one lane, and the codes of the two waves. -/
structure Case where
  instr : Instr
  op : Fin 2 → Pending
  width : Nat
  number : Number
  code : Fin 2 → BitVec 64
  /-- Recognizes the store of a wave. -/
  test : Fin 2 → Pending → Bool

/-- Lane 0 is active. Registers 2 and 3 hold the code and register 1 the address 0. -/
def Case.regs (c : Case) (i : Fin 2) : Regs where
  sgpr index := if index = execReg then 1 else 0
  vgpr index := Vector.replicate 64 (if index = 2 then (c.code i).extractLsb' 0 32
    else if index = 3 then (c.code i).extractLsb' 32 32 else 0)
  scc := false

def Case.program (c : Case) : Program := Joint.code [c.instr, .waitcnt none true, .endpgm]

def Case.start (c : Case) : Machine Unit 2 where
  global _ := 0
  lds _ _ := 0
  wave _ i := { regs := c.regs i, pc := 0 }

def Case.cell (c : Case) : Joint := { address := 0, width := c.width, number := c.number }

/-- The words that wave `i` stores. -/
def Case.word (c : Case) (i : Fin 2) (address : Nat) : Word :=
  if address = 0 then (c.code i).extractLsb' 0 32 else (c.code i).extractLsb' 32 32

def Case.cells (c : Case) : Cells Unit 2 where
  joint _ interval byte := if interval = 0 ∧ byte < c.width then some c.cell else none
  joined _ _ address value := ∃ i, value = c.word i address

/-- What a case has to satisfy. Each part is computed. -/
structure Case.Fits (c : Case) : Prop where
  width : c.width ≤ 4 ∨ c.width = 8
  positive : 0 < c.width
  effect : ∀ i, c.instr.effect (c.regs i) 1 = .memory .lgkm (c.op i)
  wide : ∀ i, (c.op i).width = c.width
  size : ∀ i, (c.op i).size = c.cell.size
  plain : ∀ i, (c.op i).isLate = false
  atomic : ∀ i, (c.op i).isAtomic = false
  silent : ∀ i, (c.op i).reads = []
  quiet : ∀ i view, (c.op i).writes view = []
  known : ∀ i op, c.test i op = true → op = c.op i
  free : ∀ i, (c.op i).vregs = [] ∧ (c.op i).sregs = []
  global : ∀ i, (c.op i).stores .global = []
  written : ∀ i space, (c.op i).written space = (c.op i).stores space
  entries : ∀ i, ∀ entry ∈ (c.op i).stores .lds, entry.1 % c.cell.size = 0 ∧
    entry.1 + c.cell.size ≤ c.width ∧ c.cell.word entry.1 = entry.1 ∧ entry.2 = c.word i entry.1
  first : ∀ i, ∃ value, (0, value) ∈ (c.op i).stores .lds
  accesses : ∀ i, ∀ index < ((c.op i).stores .lds).length, (c.op i).access? index = some (0, c.code i)
  /-- The first word of either wave with the second word of either. -/
  same : ∀ i j k l, c.number.Same c.width (c.word j 4 ++ c.word i 0) (c.word l 4 ++ c.word k 0)
  races : (c.start.run? c.program [.issue () 0, .issue () 1]).any (fun m =>
    (m.wave () 0).lgkm.any (c.test 0) && (m.wave () 1).lgkm.any (c.test 1)) = true

variable {c : Case}

def Case.plan : Plan Unit 2 where
  globalStart _ := 0
  globalEnd _ := 0
  ldsAt _ _ _ := 0
  globalOwner _ := none
  ldsOwner _ _ _ := none

def Case.point (c : Case) (i : Fin 2) : Nat → Point
  | 0 => { regs := c.regs i, pc := 0 }
  | 1 => { regs := c.regs i, pc := 1, lgkm := [c.op i], issued := [c.op i], recent := [c.op i] }
  | 2 => { regs := c.regs i, pc := 2, issued := [c.op i], recent := [c.op i] }
  | _ => { regs := c.regs i, pc := 2, issued := [c.op i], recent := [c.op i], finished := true }

def Case.path (c : Case) : Path Unit 2 where
  point _ i := c.point i
  length _ _ := 3
  barriers _ := 0

theorem no_race_global (fits : c.Fits) {i : Fin 2} {byte : Nat} : ¬(c.op i).StoresAt .global byte := by
  rintro ⟨entry, member, -⟩
  rw [Pending.placed_plain (fits.plain i), fits.global i] at member
  cases member

theorem no_reads (fits : c.Fits) {i : Fin 2} {space : Space} {byte : Nat} : ¬(c.op i).ReadsAt space byte := by
  rintro ⟨entry, member, -⟩
  rw [fits.silent i] at member
  cases member

theorem quiet (fits : c.Fits) (i : Fin 2) (instr : Instr) : (c.op i).hazard instr = false := by
  simp only [Pending.hazard, (fits.free i).1, (fits.free i).2, List.any_nil, Bool.or_false]

theorem inside (fits : c.Fits) {k : Nat} (small : k < c.width) :
    c.cells.joint () 0 k = some c.cell := by simp [Case.cells, small]

theorem next (fits : c.Fits) (i : Fin 2) (n : Nat) (less : n < 3) :
    Case.plan.NextWith c.cells c.program Joint.access () i (c.point i n) (c.point i (n + 1)) := by
  match n with
  | 0 =>
    have bound : c.width ≤ 8 := by have := fits.width; omega
    have regs : c.point i 1 = Case.plan.push () (c.point i 0) .lgkm (c.op i) 1 := by
      simp [Case.point, Plan.push, fits.quiet, Regs.setAll]
    rw [regs]
    refine .share (op := c.op i) (queue := .lgkm) (size := 1) (instr := c.instr)
      rfl rfl (by simp [Case.point]) (fits.effect i) ⟨?_, ?_, ?_⟩ (fits.silent i) ?_ (fits.plain i)
    · intro entry member; rw [fits.silent i] at member; cases member
    · intro entry member; rw [fits.written, fits.global] at member; cases member
    · intro entry member
      rw [fits.written] at member
      obtain ⟨aligned, high, -⟩ := fits.entries i entry member
      rw [fits.size]
      exact ⟨aligned, high.trans bound⟩
    · intro space entry member
      cases space with
      | global => rw [fits.global] at member; cases member
      | lds =>
        obtain ⟨-, high, word, value⟩ := fits.entries i entry member
        refine .inr (.inr (.inr ⟨rfl, c.cell, (fits.wide i).symm, word, fun k small => ?_, ⟨i, value⟩,
          fun index found => ⟨_, fits.accesses i index (List.getElem?_eq_some_iff.mp found).1⟩⟩))
        rw [fits.size] at small
        exact inside fits (by omega)
  | 1 => exact .plan (.wait (instr := .waitcnt none true) (size := 1) rfl rfl
      (by simpa [Case.point] using quiet fits i _) rfl)
  | 2 => exact .plan (.exit (instr := .endpgm) (size := 1) rfl rfl (by simp [Case.point]) rfl)

theorem recent {i : Fin 2} {n : Nat} {op : Pending} (member : op ∈ (c.point i n).recent) : op = c.op i := by
  match n with
  | 0 => simp [Case.point] at member
  | 1 | 2 | n + 3 => simpa [Case.point] using member

theorem issued {i : Fin 2} {n : Nat} {op : Pending} (member : op ∈ (c.point i n).issued) : op = c.op i := by
  match n with
  | 0 => simp [Case.point] at member
  | 1 | 2 | n + 3 => simpa [Case.point] using member

theorem valid (fits : c.Fits) : Case.plan.ValidWith c.cells c.program Joint.access c.start c.path where
  waves_start _ _ := rfl
  points_start _ _ := rfl
  global_start := rfl
  lds_start _ := rfl
  next _ i n less := next fits i n less
  finished _ _ := rfl
  barriers _ _ := Nat.le_refl _
  stale_start _ _ _ _ h := h
  reads_apart _ _ _ _ _ _ := .inl ⟨rfl, rfl, rfl⟩
  stores_apart _ _ _ _ _ _ := rfl
  cells_apart _ shared := absurd rfl shared
  cells_covered _ shared := absurd rfl shared
  sums _ _ _ sum := by cases sum
  global_covered _ _ := .inl rfl
  lds_covered _ _ less := absurd less (Nat.not_lt_zero _)
  joint_apart _ _ _ _ := rfl
  joint_within _ interval byte cell joint := by
    simp only [Case.cells] at joint
    split at joint
    · rename_i here
      cases joint
      obtain ⟨rfl, small⟩ := here
      refine ⟨fits.width, Nat.zero_le _, by simpa [Case.cell] using small, fun k small => ?_⟩
      have := inside fits (k := k) small
      simpa [Case.cell] using this
    · cases joint
  joint_same := by
    intro _ _ _ cell a b joint first second
    simp only [Case.cells] at joint
    split at joint
    swap
    · cases joint
    cases joint
    obtain ⟨⟨i, lowA⟩, highA⟩ := first
    obtain ⟨⟨k, lowB⟩, highB⟩ := second
    have halves (x : BitVec 64) : x = x.extractLsb' 32 32 ++ x.extractLsb' 0 32 := by
      refine BitVec.eq_of_getLsbD_eq fun n small => ?_
      simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
      split <;> simp_all <;> congr 1 <;> omega
    show c.number.Same c.width a b
    rcases fits.width with narrow | wide
    · -- The upper halves are outside the access.
      obtain ⟨divides, same⟩ := fits.same i i k k
      refine ⟨divides, fun index small => ?_⟩
      have parts (x y : BitVec 64) (low : x.extractLsb' 0 32 = y.extractLsb' 0 32) :
          c.number.part x index = c.number.part y index := by
        refine BitVec.eq_of_getLsbD_eq fun n _ => ?_
        simp only [Number.part, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
        by_cases within : n < 8 * c.number.bytes
        · have less : 8 * c.number.bytes * index + n < 32 := by
            have := Nat.mul_le_of_le_div _ _ _ (show index + 1 ≤ c.width / c.number.bytes from small)
            nlinarith
          have bit := congrArg (·.getLsbD (8 * c.number.bytes * index + n)) low
          simp only [BitVec.getLsbD_extractLsb', less, decide_true, Bool.true_and, Nat.zero_add] at bit
          rw [bit]
        · simp [within]
      have value := same index small
      have first := parts (c.word i 4 ++ c.word i 0) a (BitVec.extractLsb'_append_eq_right.trans lowA.symm)
      have second := parts (c.word k 4 ++ c.word k 0) b (BitVec.extractLsb'_append_eq_right.trans lowB.symm)
      rwa [first, second] at value
    · obtain ⟨j, highA⟩ := highA wide
      obtain ⟨l, highB⟩ := highB wide
      have value := fits.same i j k l
      rw [halves a, halves b, lowA, lowB, highA, highB]
      exact value
  joint_unread _ i n _ op member byte reads := by
    cases recent member
    exact absurd reads (no_reads fits)
  joint_lands _ i n less opens := by
    have less : n < 3 := less
    match n with
    | 0 | 1 | 2 => exact absurd rfl opens
  joint_covered _ _ less := absurd less (Nat.not_lt_zero _)

theorem family (fits : c.Fits) : Choices (fun _ : Unit => Case.plan) (fun _ => c.cells) (fun _ => c.path)
    c.program Joint.access c.start where
  valid _ := valid fits
  adapts := fun _ _ _ _ _ _ _ _ ⟨_, mixed, _⟩ => mixed.elim
  joins _ _ _ _ less := absurd less (Nat.not_lt_zero _)

theorem admitted (fits : c.Fits) :
    (∃ bound, c.start.CorrectWith c.program Joint.access (fun _ => False) (· = fun _ => 0) bound
      (fun _ byte number => byte < c.width ∧ number = c.number)) ∧
    ∃ m, Machine.Reachable c.program c.start m ∧ m.Race ∧
      ∃ a ∈ (m.wave () 0).outstanding, ∃ b ∈ (m.wave () 1).outstanding,
        a.access? 0 = some (0, c.code 0) ∧ b.access? 0 = some (0, c.code 1) ∧ a.width = c.width := by
  constructor
  · obtain ⟨bound, correct⟩ := choices_expected _ _ _ _ _ _ _ _ _ 3 (fun _ _ _ => Nat.le_refl _) (family fits)
    refine ⟨bound, { correct with
      races := fun m r g i h j different a ha b hb space byte shared conflict => ?_
      result := fun m r finished => ?_ }⟩
    · rcases correct.races m r g i h j different a ha b hb space byte shared conflict with
        ⟨-, ⟨_, cell⟩, -⟩ | ⟨lds, _, ⟨_, _, _, joint, rfl⟩, same⟩
      · exact absurd rfl cell
      · simp only [Case.cells] at joint
        split at joint
        · rename_i here
          cases joint
          exact .inr ⟨lds, _, ⟨here.2, rfl⟩, same⟩
        · cases joint
    · obtain ⟨_, outcome⟩ := correct.result m r finished
      exact funext fun byte => outcome.1 byte rfl
  · obtain ⟨m, reachable, a, ha, b, hb, first, second⟩ := Joint.reach fits.races
    obtain rfl := fits.known _ _ first
    obtain rfl := fits.known _ _ second
    have writes (i : Fin 2) : (c.op i).WritesAt .lds 0 := by
      obtain ⟨value, member⟩ := fits.first i
      refine ⟨(0, value), fits.written i _ ▸ member, Nat.le_refl _, ?_⟩
      have := fits.positive
      rw [fits.size]
      simp only [Joint.size, Case.cell]; omega
    have access (i : Fin 2) : (c.op i).access? 0 = some (0, c.code i) := by
      obtain ⟨value, member⟩ := fits.first i
      exact fits.accesses i 0 (List.length_pos_of_mem member)
    exact ⟨m, reachable, ⟨(), 0, (), 1, by simp, _, ha, _, hb, .lds, 0, fun _ => rfl, writes 0, .inr (writes 1),
      by simp [fits.atomic]⟩, _, ha, _, hb, access 0, access 1, fits.wide 0⟩

/-- A store of a byte or a half word. -/
def narrow (short : Bool) (number : Number) (first second : BitVec 64) : Case where
  instr := .narrowStore short false 2 (.lds 1 0)
  op i := .nstore .lds short [(0, if i = 0 then first.extractLsb' 0 32 else second.extractLsb' 0 32)]
  width := if short then 2 else 1
  number := number
  code i := if i = 0 then first else second
  test i := Joint.isNarrow short [(0, if i = 0 then first.extractLsb' 0 32 else second.extractLsb' 0 32)]

def whole (number : Number) (first second : BitVec 64) : Case where
  instr := .store 1 2 (.lds 1 0)
  op i := .store .lds [(0, if i = 0 then first.extractLsb' 0 32 else second.extractLsb' 0 32)]
  width := 4
  number := number
  code i := if i = 0 then first else second
  test i := Joint.isWords [(0, if i = 0 then first.extractLsb' 0 32 else second.extractLsb' 0 32)]

def pair (number : Number) (first second : BitVec 64) : Case where
  instr := .dsWrite64 1 2 0
  op i := let code := if i = 0 then first else second
    .store .lds [(0, code.extractLsb' 0 32), (4, code.extractLsb' 32 32)] 2
  width := 8
  number := number
  code i := if i = 0 then first else second
  test i := let code := if i = 0 then first else second
    Joint.isPairs [(0, code.extractLsb' 0 32), (4, code.extractLsb' 32 32)]

/-- The computed parts of `Fits`. -/
macro "fits" known:term : tactic => `(tactic| exact {
  width := by decide
  positive := by decide
  effect := fun i => by
    refine congrArg (Effect.memory .lgkm) ?_
    first
      | exact congrArg (fun writes => Pending.store .lds writes) (by revert i; decide +kernel)
      | exact congrArg (fun writes => Pending.store .lds writes 2) (by revert i; decide +kernel)
      | exact congrArg (fun writes => Pending.nstore .lds _ writes) (by revert i; decide +kernel)
  wide := fun _ => rfl
  size := fun _ => rfl
  plain := fun _ => rfl
  atomic := fun _ => rfl
  silent := fun _ => rfl
  quiet := fun _ _ => rfl
  known := fun _ _ => $known
  free := fun _ => ⟨rfl, rfl⟩
  global := fun _ => rfl
  written := fun _ _ => rfl
  entries := by decide +kernel
  first := fun _ => ⟨_, List.mem_cons_self⟩
  accesses := by decide +kernel
  same := by decide +kernel
  races := by decide +kernel })

end AMDGPU.Plan.JointCell

open AMDGPU.Plan.JointCell in
theorem AMDGPU.Plan.joint_cell_expected : AMDGPU.Plan.JointCellExpected := by
  have found (c : Case) (good : c.Fits) (width : Nat) (number : Number) (first second : BitVec 64)
      (same : c.width = width ∧ c.number = number ∧ c.code 0 = first ∧ c.code 1 = second) :
      ∃ (program : Program) (access : Access) (start : Machine Unit 2) (final : Memory),
        (∃ bound, start.CorrectWith program access (fun _ => False) (· = final) bound
          (fun _ byte listed => byte < width ∧ listed = number)) ∧
        ∃ m, Machine.Reachable program start m ∧ m.Race ∧
          ∃ a ∈ (m.wave () 0).outstanding, ∃ b ∈ (m.wave () 1).outstanding,
            a.access? 0 = some (0, first) ∧ b.access? 0 = some (0, second) ∧ a.width = width := by
    obtain ⟨rfl, rfl, rfl, rfl⟩ := same
    exact ⟨c.program, Joint.access, c.start, fun _ => 0, admitted good⟩
  intro case member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact found (narrow false .bits 0x5a 0x5a) (by fits Joint.of_isNarrow) _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
  · exact found (narrow true .bf16 0x7fc0 0xff81) (by fits Joint.of_isNarrow) _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
  · exact found (narrow true .fp16 0x7e00 0xfc01) (by fits Joint.of_isNarrow) _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
  · exact found (whole .fp32 0x7fc00000 0xff800001) (by fits Joint.of_isWords) _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
  · exact found (whole .bf16 0x3f807fc0 0x3f80ff81) (by fits Joint.of_isWords) _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
  · exact found (pair .fp64 0x7ff8000000000000 0xfff8000000000001) (by fits Joint.of_isPairs) _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
  · exact found (pair .fp32 0x3f8000007fc00000 0x3f800000ff800001) (by fits Joint.of_isPairs) _ _ _ _ ⟨rfl, rfl, rfl, rfl⟩
