import AMDGPU.AITER.BwdPreprocessArithmetic
import AMDGPU.AITER.BwdPreprocessSource
import AMDGPU.Reconstruct.StraightLineShare

/-!
The rows a wave works on, the memory the kernel is expected to leave, and the validity of the memory
operations that load inputs, share reduced rows in LDS and store `Delta`. Lane `l` of wave `i` works
on elements `8 * (l % 16)` to `8 * (l % 16) + 7` of the rows `4 * i + l / 16` and
`4 * i + l / 16 + 32` of its workgroup.
-/

namespace AMDGPU.AITER.BwdPreprocess.Common

open StraightLine Lowering Source

/-- Row `r` of a workgroup. -/
def row {grid : Grid} (g : grid.Group) (r : Nat) (lt : r < 64) : Row grid where
  batch := g.2.1
  head := g.2.2
  query := ⟨64 * g.1 + r, by have := g.1.isLt; omega⟩

/-- The two rows that lane `l` of wave `i` works on. -/
def lowRow {grid : Grid} (g : grid.Group) (i : Fin 8) (l : Fin 64) : Row grid :=
  row g (4 * i + l / 16) (by omega)

def highRow {grid : Grid} (g : grid.Group) (i : Fin 8) (l : Fin 64) : Row grid :=
  row g (4 * i + l / 16 + 32) (by omega)

theorem lowRow_congr {grid : Grid} (g : grid.Group) (i : Fin 8) (l m : Fin 64)
    (same : l.val / 16 = m.val / 16) : lowRow g i l = lowRow g i m := by
  simp only [lowRow, same]

theorem highRow_congr {grid : Grid} (g : grid.Group) (i : Fin 8) (l m : Fin 64)
    (same : l.val / 16 = m.val / 16) : highRow g i l = highRow g i m := by
  simp only [highRow, same]

instance {grid : Grid} (a : Args) (t : Row grid) : Decidable (a.Active t) :=
  inferInstanceAs (Decidable ((t.query : Int) < a.maxSeqlen.toInt))

/-- The dword at element `d` of a row. A masked row reads zero. -/
def dword (active : Prop) [Decidable active] (memory : Memory) (address d : Nat) : Word :=
  if active then memory.read (address + 2 * d) else 0

/-- Element `d` of a row, extended to binary32. A masked row reads zero. -/
def factor (active : Prop) [Decidable active] (memory : Memory) (address d : Nat) : Word :=
  if active then bf16 memory (address + 2 * d) else 0

theorem dword_low (active : Prop) [Decidable active] (memory : Memory) (address d : Nat) :
    dword active memory address d <<< 16 = factor active memory address d := by
  unfold dword factor
  split
  · exact low_half ..
  · rfl

theorem dword_high (active : Prop) [Decidable active] (memory : Memory) (address d : Nat) :
    0xffff0000 &&& dword active memory address d = factor active memory address (d + 1) := by
  unfold dword factor
  split
  · exact high_half ..
  · rfl

/-- The registers at the start of `main`, whether the firmware or the prologue loaded them. -/
structure Ready {grid : Grid} (a : Args) (kernarg : BitVec 64) (memory : Memory) (g : grid.Group)
    (i : Fin 8) (x : Point) : Prop where
  full : x.regs.Full
  interval : x.interval = 0
  pointer : x.regs.pair 0 = kernarg
  out : x.regs.pair 2 = a.out
  dOut : x.regs.pair 4 = a.dOut
  delta : x.regs.pair 6 = a.delta
  strideOutB : x.regs.sgpr 8 = a.strideOutB
  strideOutH : x.regs.sgpr 9 = a.strideOutH
  strideOutM : x.regs.sgpr 10 = a.strideOutM
  strideDOutB : x.regs.sgpr 11 = a.strideDOutB
  strideDOutH : x.regs.sgpr 12 = a.strideDOutH
  strideDOutM : x.regs.sgpr 13 = a.strideDOutM
  strideDeltaB : x.regs.sgpr 14 = a.strideDeltaB
  strideDeltaH : x.regs.sgpr 15 = a.strideDeltaH
  group_x : x.regs.sgpr 16 = BitVec.ofNat 32 g.1
  group_y : x.regs.sgpr 17 = BitVec.ofNat 32 g.2.1
  group_z : x.regs.sgpr 18 = BitVec.ofNat 32 g.2.2
  workitem : ∀ lane : Fin 64, (x.regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i + lane)
  maxSeqlen : memory.read (kernarg.toNat + 56) = a.maxSeqlen

theorem Ready.dOut_halves {grid : Grid} {a : Args} {kernarg : BitVec 64} {memory : Memory}
    {g : grid.Group} {i : Fin 8} {x : Point} (ready : Ready a kernarg memory g i x) :
    x.regs.sgpr 4 = a.dOut.extractLsb' 0 32 ∧ x.regs.sgpr 5 = a.dOut.extractLsb' 32 32 :=
  pair_halves _ _ ready.dOut

section Masks

theorem mask_bit (f : Fin 64 → Bool) (l : Fin 64) : (BitVec.ofFnLE f).getLsbD l = f l := by
  simp

variable {grid : Grid} (a : Args) (g : grid.Group)

theorem mask_row (queries : 64 * grid.x ≤ 2 ^ 31) (r : Nat) (lt : r < 64) :
    (BitVec.ofNat 32 g.1 <<< 6 ||| BitVec.ofNat 32 r).slt a.maxSeqlen =
      decide (a.Active (row g r lt)) := by
  have := g.1.isLt
  rw [query_or _ _ lt, slt_query (by omega)]
  rfl

/-- The mask of the lanes that store: active rows, in wave 0 only. -/
theorem store_mask (i : Fin 8) (rows : Fin 64 → Prop) [DecidablePred rows] :
    (BitVec.ofFnLE fun l => decide (rows l)) &&&
        (if (BitVec.ofNat 32 (64 * i + (0 : Fin 64)) >>> 6 == (0 : Word)) = true then
          0xffffffffffffffff#64 else 0#64) =
      BitVec.ofFnLE fun l => decide (rows l ∧ i = 0) := by
  rw [first_wave]
  apply BitVec.eq_of_getLsbD_eq
  intro bit lt
  rw [BitVec.getLsbD_and, mask_bit _ ⟨bit, lt⟩, mask_bit _ ⟨bit, lt⟩, Bool.decide_and]
  congr 1
  by_cases h : i = 0
  · rw [ite_eq_left (decide_eq_true h), decide_eq_true h]
    exact BitVec.getLsbD_allOnes.trans (decide_eq_true lt)
  · rw [ite_eq_right (by simpa using h), decide_eq_false h]
    exact BitVec.getLsbD_zero

theorem reverse_one : BitVec.reverse (1 : Word) = 0x80000000#32 := by decide +kernel

/-- A pointer below 2^48 in the resource words the kernel builds. -/
theorem resource_eq (p : BitVec 64) (lt : p.toNat < 2 ^ 48) :
    (if (p.extractLsb' 32 32 &&& 65535).extractLsb' 16 16 = 0 ∧ rawFormat 0x27000 = true then
      some (Buffer.mk ((p.extractLsb' 32 32 &&& 65535).extractLsb' 0 16 ++
        p.extractLsb' 0 32).toNat 2147483646) else none) = some ⟨p.toNat, 2147483646⟩ := by
  have low : (p.extractLsb' 32 32 &&& 65535).toNat = p.toNat / 2 ^ 32 := by
    rw [BitVec.toNat_and, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
    show _ &&& (2 ^ 16 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  have zero : (p.extractLsb' 32 32 &&& 65535).extractLsb' 16 16 = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, low, Nat.shiftRight_eq_div_pow]
    show _ = 0
    omega
  rw [ite_eq_left ⟨zero, by decide +kernel⟩]
  congr 2
  rw [toNat_append, BitVec.extractLsb'_toNat, low, BitVec.extractLsb'_toNat]
  simp only [Nat.shiftRight_eq_div_pow]
  omega

/-- A load through the resource sees an active row and zero for a masked one. -/
theorem load_dword (active : Prop) [Decidable active] (memory : Memory) (base : Nat) (index : Int)
    (range : active → 0 ≤ index ∧ index % 2 = 0 ∧ 2 * (index + 128) ≤ 2 ^ 31)
    (c k : Nat) (hc : c < 16) (hk : k < 4) :
    (((Buffer.mk base 2147483646).address? ((if active then
        BitVec.ofInt 32 (2 * (index + (8 * c : Nat))) else 0x80000000#32).toNat + 4 * k)).map
      memory.read).getD 0 = dword active memory (base + 2 * index.toNat) (8 * c + 2 * k) := by
  unfold dword Buffer.address?
  split
  · rename_i h
    obtain ⟨low, -, high⟩ := range h
    rw [toNat_ofInt (by omega) (by omega), ite_eq_left (by simp only; omega)]
    simp only [Option.map_some, Option.getD_some]
    congr 1
    omega
  · rw [ite_eq_right (by simp only [BitVec.toNat_ofNat]; omega)]
    rfl

end Masks

/-- The factors of a row. A masked row counts as zero. -/
def rowOut {grid : Grid} (a : Args) (memory : Memory) (t : Row grid) : Nat → Word :=
  factor (a.Active t) memory (a.outAddress t)

def rowDOut {grid : Grid} (a : Args) (memory : Memory) (t : Row grid) : Nat → Word :=
  factor (a.Active t) memory (a.dOutAddress t)

/-- The reduced value of a row. -/
def rowValue (target : Target) {grid : Grid} (a : Args) (memory : Memory) (t : Row grid) : Word :=
  deltaTree.eval target (rowOut a memory t) (rowDOut a memory t)

theorem rowValue_active (target : Target) {grid : Grid} (a : Args) (memory : Memory) (t : Row grid)
    (active : a.Active t) : rowValue target a memory t = deltaValue target a memory t := by
  have factors (address : Nat) : factor (a.Active t) memory address =
      fun d => bf16 memory (address + 2 * d) := funext fun d => ite_eq_left active
  rw [rowValue, rowOut, rowDOut, factors, factors]
  rfl

/-- The three controls of the reduction give every lane a source. -/
theorem fetch_ror (R : Reads) (count : Fin 16) (src : VReg) (l : Fin 64) :
    R.fetch (.rowRor count) src l = R.v src ((Dpp.rowRor count).source l) := if_pos rfl

theorem fetch_mirror (R : Reads) (src : VReg) (l : Fin 64) :
    R.fetch .rowHalfMirror src l = R.v src (Dpp.rowHalfMirror.source l) := if_pos rfl

theorem fetch_quad (R : Reads) (a b c d : Fin 4) (src : VReg) (l : Fin 64) :
    R.fetch (.quadPerm a b c d) src l = R.v src ((Dpp.quadPerm a b c d).source l) := if_pos rfl

/-- A register whose value at a later point adds the partner lane's value to the lane's own, in either
order of the operands. -/
def Adds (target : Target) (source : Fin 64 → Fin 64) (before after : Fin 64 → Word) : Prop :=
  ∀ value : Fin 64 → Word, (∀ l, before l = value l) →
    ∀ l, after l = F32.add target (value l) (value (source l)) ∨
      after l = F32.add target (value (source l)) (value l)

/-- One reduction step, from the lanes that the DPP controls select. -/
theorem exchange_step {target : Target} {f : Nat → Nat → Value} {partner : Nat → Nat}
    {source : Fin 64 → Fin 64}
    (selects : ∀ l, (source l).val = 16 * (l.val / 16) + partner (l.val % 16))
    (inside : ∀ c < 16, partner c < 16) {before after : Fin 64 → Word}
    (held : ∀ l : Fin 64, F32.decode (before l) = f (l / 16) (l % 16))
    (step : Adds target source before after) (l : Fin 64) :
    F32.decode (after l) = exchangeValue partner (f (l / 16)) (l % 16) := by
  have bound := inside (l % 16) (Nat.mod_lt _ (by decide))
  have added : F32.decode (after l) =
      F32.decode (F32.addValue (F32.decode (before l)) (F32.decode (before (source l)))) := by
    rcases step before (fun _ => rfl) l with sum | sum <;> rw [sum, F32.decode_add]
    rw [F32.addValue_comm]
  rw [added, held, held, selects l, show (16 * (l.val / 16) + partner (l.val % 16)) / 16 = l / 16 by omega,
    show (16 * (l.val / 16) + partner (l.val % 16)) % 16 = partner (l.val % 16) by omega]
  rfl

/-- Four such steps, at distance 8, 4, 2 and 1, reduce the 16 lanes of a row to one value. The bits of a NaN
may differ between the lanes. -/
theorem reduced_row {target : Target} {grid : Grid} {a : Args} {memory : Memory} {t : Fin 64 → Row grid}
    (rows : ∀ l m : Fin 64, l.val / 16 = m.val / 16 → t l = t m)
    {lanes sum8 sum4 sum2 sum1 : Fin 64 → Word}
    (start : ∀ l : Fin 64, lanes l =
      (laneTree (l % 16)).eval target (rowOut a memory (t l)) (rowDOut a memory (t l)))
    (step8 : Adds target (Dpp.rowRor 8).source lanes sum8)
    (step4 : Adds target (fun l => Dpp.rowHalfMirror.source ((Dpp.quadPerm 3 2 1 0).source l)) sum8 sum4)
    (step2 : Adds target (Dpp.quadPerm 2 3 0 1).source sum4 sum2)
    (step1 : Adds target (Dpp.quadPerm 1 0 3 2).source sum2 sum1) (l : Fin 64) :
    F32.decode (sum1 l) = F32.decode (rowValue target a memory (t l)) := by
  let first (r : Nat) : Row grid := t ⟨16 * r % 64, Nat.mod_lt _ (by decide)⟩
  let f (r c : Nat) : Word := (laneTree c).eval target (rowOut a memory (first r)) (rowDOut a memory (first r))
  have same (l : Fin 64) : first (l / 16) = t l := rows _ _ (by
    show 16 * (l.val / 16) % 64 / 16 = _
    omega)
  have held (l : Fin 64) : F32.decode (lanes l) = (fun r c => F32.decode (f r c)) (l / 16) (l % 16) := by
    dsimp only
    rw [start, ← same]
  have held := exchange_step ror_source (by unfold partner8; omega)
    (f := fun r c => F32.decode (f r c)) held step8
  have held := exchange_step mirror_source (by unfold partner4; omega)
    (f := fun r => exchangeValue partner8 fun c => F32.decode (f r c)) held step4
  have held := exchange_step swap2_source (by unfold partner2; omega)
    (f := fun r => exchangeValue partner4 (exchangeValue partner8 fun c => F32.decode (f r c))) held step2
  have held := exchange_step swap1_source (by unfold partner1; omega)
    (f := fun r => exchangeValue partner2 (exchangeValue partner4 (exchangeValue partner8
      fun c => F32.decode (f r c)))) held step1 l
  rw [held, rowValue, ← same l, ← reduce_row _ _ _ (Nat.mod_lt l.val (by decide : 16 > 0))]
  rw [← decode_exchange target, ← decode_exchange target, ← decode_exchange target,
    ← decode_exchange target]

section Plan

/-- The preconditions with the argument offsets of the captured code objects. -/
abbrev CapturedPre (a : Args) (grid : Grid) (kernarg : BitVec 64) (memory : Memory) : Prop :=
  Pre capturedKernargs a grid kernarg memory

variable {grid : Grid} (a : Args) (start : Machine grid.Group 8)

/-- The workgroup of a row. -/
def groupOf (t : Row grid) : grid.Group :=
  (⟨t.query / 64, by have := t.query.isLt; omega⟩, t.batch, t.head)

/-- An active row whose `Delta` entry contains the byte. -/
def Holds (t : Row grid) (byte : Nat) : Prop :=
  a.Active t ∧ a.deltaAddress t ≤ byte ∧ byte < a.deltaAddress t + 4

open Classical in
/-- Wave 0 of each workgroup writes its rows of `Delta`. In the first interval the wave
that reduces row `r` writes it to LDS, where byte `b` belongs to row `rowOf b`. Memory decides which
of the 16 lanes' words remains there. `held` is that word for each row. -/
noncomputable def plan (held : Row grid → Word) (rowOf : Nat → Nat) (a : Args) (start : Machine grid.Group 8) :
    Plan grid.Group 8 where
  globalStart := start.global
  globalEnd byte := if h : ∃ t : Row grid, Holds a t byte then
    wordByte (held h.choose) (byte - a.deltaAddress h.choose) else
    start.global byte
  ldsAt g
    | 0 => start.lds g
    | _ + 1 => fun byte => if lt : byte < 256 then
        wordByte (held (row g (rowOf byte % 64) (Nat.mod_lt _ (by decide))))
          (byte % 4) else start.lds g byte
  globalOwner byte := if h : ∃ t : Row grid, Holds a t byte then some (groupOf h.choose, 0) else none
  ldsOwner _
    | 0, byte => if byte < 256 then some ⟨rowOf byte % 32 / 4, by omega⟩ else none
    | _ + 1, _ => none

variable {a start} {held : Row grid → Word} {rowOf : Nat → Nat} {kernarg : BitVec 64}

theorem holds_unique (pre : CapturedPre a grid kernarg start.global)
    {t u : Row grid} {byte : Nat} (ht : Holds a t byte) (hu : Holds a u byte) : t = u := by
  apply pre.injective t u ht.1 hu.1
  have := (pre.delta_index t ht.1).1
  have := (pre.delta_index u hu.1).1
  have := ht.2
  have := hu.2
  simp only [Args.deltaAddress] at *
  omega

theorem plan_written (pre : CapturedPre a grid kernarg start.global) {t : Row grid}
    (active : a.Active t) {k : Nat} (lt : k < 4) :
    (plan held rowOf a start).globalOwner (a.deltaAddress t + k) = some (groupOf t, 0) ∧
    (plan held rowOf a start).globalEnd (a.deltaAddress t + k) = wordByte (held t) k := by
  have holds : Holds a t (a.deltaAddress t + k) := ⟨active, by omega, by omega⟩
  have some : ∃ u, Holds a u (a.deltaAddress t + k) := ⟨t, holds⟩
  have same : some.choose = t := holds_unique pre some.choose_spec holds
  constructor
  · simp only [plan, dite_eq_left some, same]
  · simp only [plan, dite_eq_left some, same, Nat.add_sub_cancel_left]

theorem plan_unwritten {byte : Nat} (h : ¬Written a grid byte) :
    (plan held rowOf a start).globalOwner byte = none ∧
      (plan held rowOf a start).globalEnd byte = start.global byte := by
  have none : ¬∃ t : Row grid, Holds a t byte := h
  constructor <;> simp only [plan, dite_eq_right none]

/-- Any aligned word of the readable memory can be loaded in any interval. -/
theorem readable (pre : CapturedPre a grid kernarg start.global) (g : grid.Group)
    (interval : Nat) {address : Nat} (aligned : address % 4 = 0)
    (inside : ∀ k < 4, Readable a grid kernarg (address + k)) :
    (plan held rowOf a start).ReadableWord (access 256 a grid kernarg) g interval .global address :=
  ⟨⟨aligned, inside⟩, fun k lt =>
    plan_unwritten fun written => pre.separate _ written (inside k lt)⟩

theorem readable_kernarg (pre : CapturedPre a grid kernarg start.global) (g : grid.Group)
    (interval : Nat) {k : Nat} (lt : k < 15) :
    (plan held rowOf a start).ReadableWord (access 256 a grid kernarg) g interval .global
      (kernarg.toNat + 4 * k) :=
  readable pre g interval (by have := pre.kernarg_aligned; omega)
    fun j lt => .inl ⟨by omega, by omega⟩

/-- The offset `0x80000000` of a masked lane fails the range check. -/
theorem masked_address (base k : Nat) :
    (Buffer.mk base 2147483646).address? ((0x80000000#32).toNat + 0 + k) = none := by
  refine ite_eq_right ?_
  simp only [BitVec.toNat_ofNat]
  omega

/-- A load address that passes the range check belongs to an active row. -/
theorem load_address {active : Prop} [Decidable active] {base : Nat} {index : Int}
    (range : active → 0 ≤ index ∧ index % 2 = 0 ∧ 2 * (index + 128) ≤ 2 ^ 31)
    {c k address : Nat} (hc : c < 16)
    (inside : (Buffer.mk base 2147483646).address? ((if active then
      BitVec.ofInt 32 (2 * (index + (8 * c : Nat))) else 0x80000000#32).toNat + 0 + 4 * k) =
        some address) (_ : k < 4) :
    active ∧ index % 2 = 0 ∧ address = base + 2 * index.toNat + 16 * c + 4 * k := by
  by_cases h : active
  · obtain ⟨low, even, high⟩ := range h
    rw [ite_eq_left h, toNat_ofInt (by omega) (by omega)] at inside
    unfold Buffer.address? at inside
    split at inside
    · have := Option.some.inj inside
      dsimp only at this
      exact ⟨h, even, by omega⟩
    · cases inside
  · rw [ite_eq_right h, masked_address] at inside
    cases inside

/-! Loads of the inputs. -/

/-- The byte offset at which lane `l` loads from row `t`. A masked row gives one out of range. -/
def inputOffset (a : Args) (index : Row grid → Int) (t : Row grid) (l : Fin 64) : Word :=
  if a.Active t then BitVec.ofInt 32 (2 * (index t + (8 * (l % 16) : Nat))) else 0x80000000#32

/-- What a launch guarantees of an input with this pointer and these row indices. -/
structure Input (a : Args) (grid : Grid) (kernarg pointer : BitVec 64) (index : Row grid → Int) :
    Prop where
  range : ∀ t, a.Active t → 0 ≤ index t ∧ index t % 2 = 0 ∧ 2 * (index t + 128) ≤ 2 ^ 31
  aligned : pointer.toNat % 4 = 0
  reads : ∀ t, a.Active t → ∀ byte, pointer.toNat + 2 * (index t).toNat ≤ byte →
    byte < pointer.toNat + 2 * (index t).toNat + 256 → Readable a grid kernarg byte

theorem out_input {memory : Memory} (pre : CapturedPre a grid kernarg memory) :
    Input a grid kernarg a.out a.outIndex where
  range := pre.out_index
  aligned := pre.pointers_aligned.1
  reads t active _ low high := .inr ⟨t, active, .inl ⟨low, high⟩⟩

theorem dOut_input {memory : Memory} (pre : CapturedPre a grid kernarg memory) :
    Input a grid kernarg a.dOut a.dOutIndex where
  range := pre.dOut_index
  aligned := pre.pointers_aligned.2.1
  reads t active _ low high := .inr ⟨t, active, .inr ⟨low, high⟩⟩

section Load

variable (T : Trace grid.Group 8) {n reg resource size : Nat} {pointer : BitVec 64}
  {index : Row grid → Int}

/-- The four dwords that a lane loads from its row. -/
theorem load_values (found : T.steps[n]? = some (.bufferLoad 4 reg reg resource 0, size))
    (buffer : (T.reads n).buffer? resource = some ⟨pointer.toNat, 2147483646⟩)
    (input : Input a grid kernarg pointer index) (t : Row grid) (l : Fin 64)
    (offset : T.v n reg l = inputOffset a index t l) {k : Nat} (lt : k < 4) :
    T.v (n + 1) (reg + k) l = dword (a.Active t) T.plan.globalStart
      (pointer.toNat + 2 * (index t).toNat) (8 * (l % 16) + 2 * k) := by
  have written := advance_lane (P := T.plan) (g := T.group) (reg := reg + k) (T.full_at n)
    (.bufferLoad 4 reg reg resource 0, size)
    (List.mem_map.mpr ⟨k, List.mem_range.mpr lt, rfl⟩) l
  rw [Trace.v, T.point_succ found, written]
  change Instr.laneValue (T.reads n) (.bufferLoad 4 reg reg resource 0) (reg + k) l = _
  simp only [Instr.laneValue, buffer, Trace.reads_v, Trace.reads_global, offset, inputOffset,
    Nat.add_zero, Nat.add_sub_cancel_left]
  exact load_dword _ _ _ _ (input.range t) _ k (Nat.mod_lt _ (by decide)) lt

theorem load_valid (planned : T.plan = plan held rowOf a start) {i : Fin 8}
    (pre : CapturedPre a grid kernarg start.global)
    (buffer : (T.reads n).buffer? resource = some ⟨pointer.toNat, 2147483646⟩)
    (input : Input a grid kernarg pointer index) (t : Fin 64 → Row grid)
    (offset : ∀ l, T.v n reg l = inputOffset a index (t l) l) :
    MemoryValid T.plan (access 256 a grid kernarg) T.group i (T.point n)
      (.bufferLoad 4 reg reg resource 0, size) := by
  refine T.bufferLoad_valid buffer fun l k lt address inside => ?_
  rw [offset] at inside
  obtain ⟨active, even, rfl⟩ := load_address (input.range _) (Nat.mod_lt _ (by decide)) inside lt
  have aligned := input.aligned
  have bound : l.val % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [planned]
  exact readable pre _ _ (by omega) fun j small => input.reads _ active _ (by omega) (by omega)

/-- The same values as four equations, for register evaluation. -/
theorem loaded_row (found : T.steps[n]? = some (.bufferLoad 4 reg reg resource 0, size))
    (buffer : (T.reads n).buffer? resource = some ⟨pointer.toNat, 2147483646⟩)
    (input : Input a grid kernarg pointer index) (t : Row grid) (l : Fin 64)
    (offset : T.v n reg l = inputOffset a index t l) :
    let value (d : Nat) := dword (a.Active t) T.plan.globalStart
      (pointer.toNat + 2 * (index t).toNat) (8 * (l % 16) + d)
    T.v (n + 1) reg l = value 0 ∧ T.v (n + 1) (reg + 1) l = value 2 ∧
      T.v (n + 1) (reg + 2) l = value 4 ∧ T.v (n + 1) (reg + 3) l = value 6 :=
  have values {k : Nat} (lt : k < 4) := load_values T found buffer input t l offset lt
  ⟨values (k := 0) (by decide), values (k := 1) (by decide), values (k := 2) (by decide),
    values (k := 3) (by decide)⟩

end Load

/-! Register values of a wave from the launch values. -/

/-- One wave through `main`. -/
def mainTrace (main : List Step)
    (keepsExec : main.all (fun step => !(step.1.definedS.contains execReg ||
      step.1.definedS.contains (execReg + 1))) = true)
    (straight : main.all (·.1.straight) = true) (P : Plan grid.Group 8) (g : grid.Group) (x : Point)
    (full : x.regs.Full) : Trace grid.Group 8 where
  plan := P
  group := g
  first := x
  steps := main
  full := full
  keepsExec := keepsExec
  straight := straight

section Start

variable {main : List Step} {keepsExec} {straight} {P : Plan grid.Group 8} {g : grid.Group}
  {x : Point} (full : x.regs.Full)

theorem start_s (reg : SReg) :
    (mainTrace main keepsExec straight P g x full).s 0 reg = x.regs.sgpr reg := rfl
theorem start_q (reg : SReg) :
    (mainTrace main keepsExec straight P g x full).q 0 reg = x.regs.pair reg := rfl
theorem start_v (reg : VReg) (l : Fin 64) :
    (mainTrace main keepsExec straight P g x full).v 0 reg l = (x.regs.vgpr reg)[l] := rfl
theorem start_memory :
    (mainTrace main keepsExec straight P g x full).plan.globalStart = P.globalStart := rfl

end Start

/-- Evaluate a register back to the given facts and the launch values that `ready` gives. -/
macro "wave_value " ready:ident " [" facts:Lean.Parser.Tactic.simpLemma,+ "]" : tactic =>
  `(tactic| straight_line [$facts,*, start_s, start_q, start_v, start_memory,
    Ready.pointer $ready, Ready.out $ready, Ready.dOut_halves $ready, Ready.delta $ready,
    Ready.strideOutB $ready, Ready.strideOutH $ready, Ready.strideOutM $ready,
    Ready.strideDOutB $ready, Ready.strideDOutH $ready, Ready.strideDOutM $ready,
    Ready.strideDeltaB $ready, Ready.strideDeltaH $ready, Ready.group_x $ready,
    Ready.group_y $ready, Ready.group_z $ready, Ready.workitem $ready, Ready.maxSeqlen $ready])

/-! The exchange of reduced rows through LDS. -/

/-- The four bytes at `address` belong to row `r`. -/
structure RowWord (rowOf : Nat → Nat) (address r : Nat) : Prop where
  row_lt : r < 64
  aligned : address % 4 = 0
  inside : address + 4 ≤ 256
  bytes : ∀ k < 4, rowOf (address + k) = r

theorem row_word_end {address r : Nat} (word : RowWord rowOf address r) (g : grid.Group) {k : Nat}
    (lt : k < 4) : (plan held rowOf a start).ldsAt g 1 (address + k) =
      wordByte (held (row g r word.row_lt)) k := by
  have := word.inside
  have := word.aligned
  have := word.row_lt
  simp only [plan]
  rw [dite_eq_left (by omega), show (address + k) % 4 = k by omega]
  congr 3
  rw [word.bytes k lt, Nat.mod_eq_of_lt word.row_lt]

/-- The LDS words of the first interval. The 16 lanes that store a row may hold different NaNs. -/
def mixedRows : Cells grid.Group 8 where
  mixed _ interval byte := interval = 0 ∧ byte < 256

/-- The wave that reduces a row may write it. -/
theorem row_writable {address r : Nat} (word : RowWord rowOf address r) (g : grid.Group) {i : Fin 8}
    (own : r % 32 / 4 = i) : address % 4 = 0 ∧ address + 4 ≤ (access 256 a grid kernarg).ldsBytes ∧
      ∀ k < 4, (plan held rowOf a start).Owned g i 0 .lds (address + k) ∧
        (mixedRows (grid := grid)).mixed g 0 (address + k) := by
  have := word.inside
  refine ⟨word.aligned, word.inside, fun k lt => ⟨?_, rfl, by omega⟩⟩
  show (plan held rowOf a start).ldsOwner g 0 _ = _
  simp only [plan]
  rw [ite_eq_left (by omega)]
  refine congrArg some (Fin.ext ?_)
  show rowOf (address + k) % 32 / 4 = i.val
  rw [word.bytes k lt, own]

/-- What a store to LDS writes: words of the first interval, each with the value of its row. -/
structure RowsStored (target : Target) (rowOf : Nat → Nat) (a : Args) (memory : Memory)
    (g : grid.Group) (interval : Nat) (op : Pending) : Prop where
  first : interval = 0
  size : op.size = 4
  words : ∀ entry ∈ op.stores .lds, entry.1 % 4 = 0 ∧ entry.1 + 4 ≤ 256 ∧
    F32.decode entry.2 = F32.decode (rowValue target a memory
      (row g (rowOf entry.1 % 64) (Nat.mod_lt _ (by decide))))

theorem row_stored {target : Target} {memory : Memory} {address r : Nat}
    (word : RowWord rowOf address r) (g : grid.Group) {value : Word}
    (same : F32.decode value = F32.decode (rowValue target a memory (row g r word.row_lt))) :
    address % 4 = 0 ∧ address + 4 ≤ 256 ∧ F32.decode value = F32.decode (rowValue target a memory
      (row g (rowOf address % 64) (Nat.mod_lt _ (by decide)))) := by
  refine ⟨word.aligned, word.inside, same.trans ?_⟩
  have := word.row_lt
  congr 3
  exact ((congrArg (· % 64) (word.bytes 0 (by decide))).trans (Nat.mod_eq_of_lt word.row_lt)).symm

/-- `dsWrite` to words that the wave owns, where lanes may store different values. -/
theorem _root_.AMDGPU.StraightLine.Trace.dsWrite_valid_mixed {Group : Type} {waves : Nat}
    (T : Trace Group waves) {C : Cells Group waves} {access : Access} {i : Fin waves}
    {n align addr size : Nat} {words : List (VReg × Nat)}
    (aligned : ∀ lane, ∀ word ∈ words.head?, ((T.v n addr lane).toNat + word.2) % align = 0)
    (stored : ∀ lane, ∀ word ∈ words, ((T.v n addr lane).toNat + word.2) % 4 = 0 ∧
      (T.v n addr lane).toNat + word.2 + 4 ≤ access.ldsBytes ∧
      ∀ k < 4, T.plan.Owned T.group i (T.point n).interval .lds ((T.v n addr lane).toNat + word.2 + k) ∧
        C.mixed T.group (T.point n).interval ((T.v n addr lane).toNat + word.2 + k)) :
    MemoryValidWith T.plan C access T.group i (T.point n) (.dsWrite align addr words, size) := by
  obtain ⟨writes, effect, all⟩ := T.dsWrite_effect (size := size) aligned
  refine fun _ => ⟨_, _, effect, .inr (Plan.mixed_store_expected _ _ _ _ _ _ _ _ _ _
    fun entry member => ?_)⟩
  obtain ⟨lane, word, listed, rfl⟩ := (all entry).mp member
  exact stored lane word listed

theorem row_readable {address r : Nat} (word : RowWord rowOf address r) (g : grid.Group) :
    (plan held rowOf a start).ReadableWord (access 256 a grid kernarg) g 1 .lds address :=
  ⟨⟨word.aligned, word.inside⟩, fun _ _ => ⟨rfl, rfl⟩⟩

theorem row_read {address r : Nat} (word : RowWord rowOf address r) (g : grid.Group) :
    ((plan held rowOf a start).ldsAt g 1).read address =
      held (row g r word.row_lt) :=
  read_of_bytes fun _ lt => row_word_end word g lt

/-! The stores to `Delta`. -/

/-- The byte offset that a lane stores to. Only wave 0 stores, one row per lane. -/
def entryOffset (a : Args) (g : grid.Group) (i : Fin 8) (l : Fin 64) : Word :=
  if a.Active (row g l l.isLt) ∧ i = 0 then BitVec.ofInt 32 (4 * a.deltaIndex (row g l l.isLt)) else
    0x80000000#32

section Store

variable (T : Trace grid.Group 8) {n source reg resource size : Nat} {i : Fin 8}
  (pre : CapturedPre a grid kernarg start.global)
  (buffer : (T.reads n).buffer? resource = some ⟨a.delta.toNat, 2147483646⟩)
  (offset : ∀ l, T.v n reg l = entryOffset a T.group i l)
include pre buffer offset

theorem store_valid (planned : T.plan = plan held rowOf a start)
    (value : ∀ l, T.v n source l = held (row T.group l l.isLt)) :
    MemoryValid T.plan (access 256 a grid kernarg) T.group i (T.point n)
      (.bufferStore source reg resource 0, size) := by
  refine T.bufferStore_valid buffer fun l address inside => ?_
  rw [offset, entryOffset] at inside
  rw [value, planned]
  by_cases h : a.Active (row T.group l l.isLt) ∧ i = 0
  case neg =>
    rw [ite_eq_right h, show ((0x80000000#32).toNat + 0) = (0x80000000#32).toNat + 0 + 0 from rfl,
      masked_address] at inside
    cases inside
  obtain ⟨low, high⟩ := pre.delta_index _ h.1
  rw [ite_eq_left h, toNat_ofInt (by omega) (by omega)] at inside
  unfold Buffer.address? at inside
  split at inside
  case isFalse => cases inside
  have place : address = a.deltaAddress (row T.group l l.isLt) := by
    have := Option.some.inj inside
    dsimp only at this
    simp only [Args.deltaAddress]
    omega
  subst place
  have aligned := pre.pointers_aligned.2.2
  refine ⟨⟨by simp only [Args.deltaAddress]; omega, fun k lt => ⟨_, h.1, by omega, by omega⟩⟩,
    fun k lt => ?_⟩
  obtain ⟨owner, written⟩ := plan_written (rowOf := rowOf) pre h.1 lt
  refine ⟨owner.trans ?_, written⟩
  have bound := l.isLt
  have group : groupOf (row T.group l l.isLt) = T.group :=
    Prod.ext (Fin.ext (show (64 * T.group.1.val + l.val) / 64 = T.group.1.val by omega)) rfl
  exact congrArg some (Prod.ext group h.2.symm)

/-- Wave 0 stores every byte of the active entries of its workgroup. -/
theorem store_covers (found : T.steps[n]? = some (.bufferStore source reg resource 0, size)) {m : Nat}
    (lt : n < m) (first : i = 0) {t : Row grid} (active : a.Active t) (group : groupOf t = T.group)
    {byte : Nat} (low : a.deltaAddress t ≤ byte) (high : byte < a.deltaAddress t + 4) :
    Plan.Covers (T.point m).issued .global byte := by
  let l : Fin 64 := ⟨t.query % 64, Nat.mod_lt _ (by decide)⟩
  have same : row T.group l l.isLt = t := by
    rw [← group]
    exact Row.ext rfl rfl (Fin.ext (Nat.div_add_mod t.query.val 64))
  obtain ⟨least, most⟩ := pre.delta_index t active
  refine T.bufferStore_covers found lt buffer l (address := a.deltaAddress t) ?_ low high
  rw [offset, entryOffset, same, ite_eq_left ⟨active, first⟩, toNat_ofInt (by omega) (by omega),
    Buffer.address?, ite_eq_left (by dsimp only; omega)]
  dsimp only [Args.deltaAddress]
  congr 1
  omega

end Store

end Plan

end AMDGPU.AITER.BwdPreprocess.Common
