import AMDGPU.Symbolic.MetaTheory.TermEval

/-!
Terms as integers. `Term.toInt?` computes on integers without wrapping and fails where a result
leaves the range of its reader. Where it succeeds, the bits read as that type are its value, so an
address or an index becomes integer arithmetic. `Term.toInt` and `Term.noWrap` split this into a value
and the conditions under which it is right. Any other operation is read from its bits. The `64`
versions read a pair of terms as one 64-bit integer.
-/

namespace AMDGPU.Symbolic

/-- How a word is read. -/
inductive Reader | signed | unsigned
  deriving DecidableEq, Repr

namespace Reader

def read {width : Nat} (value : BitVec width) : Reader → Int
  | .signed => value.toInt
  | .unsigned => value.toNat

/-- The integers a reader can give. -/
def Fits (width : Nat) (value : Int) : Reader → Prop
  | .signed => -2 ^ (width - 1) ≤ value ∧ value < 2 ^ (width - 1)
  | .unsigned => 0 ≤ value ∧ value < 2 ^ width

instance (reader : Reader) (width : Nat) (value : Int) : Decidable (reader.Fits width value) := by
  cases reader <;> unfold Fits <;> infer_instance

def check (reader : Reader) (width : Nat) (value : Int) : Option Int :=
  if reader.Fits width value then some value else none

/-- The bits of an integer in range read as that integer. -/
theorem read_ofInt {reader : Reader} {width : Nat} (positive : 0 < width) {value : Int}
    (fits : reader.Fits width value) : reader.read (BitVec.ofInt width value) = value := by
  cases reader with
  | signed =>
    obtain ⟨low, high⟩ := fits
    have double : (2 : Int) ^ width = 2 * 2 ^ (width - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel positive]
    simp only [read, BitVec.toInt_ofInt]
    apply Int.bmod_eq_of_le <;> push_cast <;> omega
  | unsigned =>
    obtain ⟨low, high⟩ := fits
    simp only [read, BitVec.toNat_ofInt]
    push_cast
    rw [Int.emod_eq_of_lt low high]
    omega

/-- Both readings of a word give the word back. -/
theorem ofInt_read (reader : Reader) {width : Nat} (value : BitVec width) :
    BitVec.ofInt width (reader.read value) = value := by
  cases reader
  · exact BitVec.ofInt_toInt
  · simp [read]

theorem read_flag (reader : Reader) (value : Bool) :
    reader.read (flag value) = if value then 1 else 0 := by
  cases reader <;> cases value <;> decide

end Reader

namespace Term

section

variable (env : Env) (value : Id → LaneWord) (lane : Fin 64)

/-- The integer a term stands for in a lane, or none where a result does not fit its reader. Shifts
use the low five bits of their amount. -/
def toInt? (reader : Reader) : Term → Option Int
  | .app2 (.lanes (.bin op)) a b =>
    match op with
    | .add => (a.toInt? reader).bind fun x => (b.toInt? reader).bind fun y =>
        reader.check 32 (x + y)
    | .mul => (a.toInt? reader).bind fun x => (b.toInt? reader).bind fun y =>
        reader.check 32 (x * y)
    | .and => (a.toInt? .unsigned).bind fun x => (b.toInt? .unsigned).bind fun y =>
        reader.check 32 (x.toNat &&& y.toNat : Nat)
    | .or => (a.toInt? .unsigned).bind fun x => (b.toInt? .unsigned).bind fun y =>
        reader.check 32 (x.toNat ||| y.toNat : Nat)
    | .shl => (a.toInt? reader).bind fun x => (b.toInt? .unsigned).bind fun n =>
        reader.check 32 (x * 2 ^ (n.toNat % 32))
    | .shr => (a.toInt? .unsigned).bind fun x => (b.toInt? .unsigned).bind fun n =>
        reader.check 32 (x / 2 ^ (n.toNat % 32))
    | .xor => (a.toInt? .unsigned).bind fun x => (b.toInt? .unsigned).bind fun y =>
        reader.check 32 (x.toNat ^^^ y.toNat : Nat)
    | .sub => (a.toInt? reader).bind fun x => (b.toInt? reader).bind fun y =>
        reader.check 32 (x - y)
    | .sar => (a.toInt? .signed).bind fun x => (b.toInt? .unsigned).bind fun n =>
        reader.check 32 (x / 2 ^ (n.toNat % 32))
  | .app2 (.lanes (.divide op)) a b =>
    (a.toInt? .signed).bind fun x => (b.toInt? .signed).bind fun y =>
      reader.check 32 (match op with | .quotient => x.tdiv y | .remainder => x.tmod y)
  | .app2 (.lanes .eq) a b =>
    (a.toInt? .unsigned).bind fun x => (b.toInt? .unsigned).bind fun y =>
      some (if x = y then 1 else 0)
  | .app2 (.lanes .slt) a b =>
    (a.toInt? .signed).bind fun x => (b.toInt? .signed).bind fun y => some (if x < y then 1 else 0)
  | .app1 (.lanes .nonzero) a => (a.toInt? .unsigned).bind fun x => some (if x = 0 then 0 else 1)
  | .app3 (.lanes .select) c a b =>
    (c.toInt? .unsigned).bind fun x => if x = 0 then b.toInt? reader else a.toInt? reader
  | term => some (reader.read (term.eval env value lane))

/-- The integer a term stands for if nothing wraps. -/
def toInt (reader : Reader) : Term → Int
  | .app2 (.lanes (.bin op)) a b =>
    match op with
    | .add => a.toInt reader + b.toInt reader
    | .mul => a.toInt reader * b.toInt reader
    | .and => ((a.toInt .unsigned).toNat &&& (b.toInt .unsigned).toNat : Nat)
    | .or => ((a.toInt .unsigned).toNat ||| (b.toInt .unsigned).toNat : Nat)
    | .shl => a.toInt reader * 2 ^ ((b.toInt .unsigned).toNat % 32)
    | .shr => a.toInt .unsigned / 2 ^ ((b.toInt .unsigned).toNat % 32)
    | .xor => ((a.toInt .unsigned).toNat ^^^ (b.toInt .unsigned).toNat : Nat)
    | .sub => a.toInt reader - b.toInt reader
    | .sar => a.toInt .signed / 2 ^ ((b.toInt .unsigned).toNat % 32)
  | .app2 (.lanes (.divide .quotient)) a b => (a.toInt .signed).tdiv (b.toInt .signed)
  | .app2 (.lanes (.divide .remainder)) a b => (a.toInt .signed).tmod (b.toInt .signed)
  | .app2 (.lanes .eq) a b => if a.toInt .unsigned = b.toInt .unsigned then 1 else 0
  | .app2 (.lanes .slt) a b => if a.toInt .signed < b.toInt .signed then 1 else 0
  | .app1 (.lanes .nonzero) a => if a.toInt .unsigned = 0 then 0 else 1
  | .app3 (.lanes .select) c a b =>
    if c.toInt .unsigned = 0 then b.toInt reader else a.toInt reader
  | term => reader.read (term.eval env value lane)

/-- Every result fits its reader. -/
def noWrap (reader : Reader) : Term → Prop
  | .app2 (.lanes (.bin op)) a b =>
    match op with
    | .add => a.noWrap reader ∧ b.noWrap reader ∧
        reader.Fits 32 (a.toInt env value lane reader + b.toInt env value lane reader)
    | .mul => a.noWrap reader ∧ b.noWrap reader ∧
        reader.Fits 32 (a.toInt env value lane reader * b.toInt env value lane reader)
    | .and => a.noWrap .unsigned ∧ b.noWrap .unsigned ∧ reader.Fits 32
        ((a.toInt env value lane .unsigned).toNat &&& (b.toInt env value lane .unsigned).toNat : Nat)
    | .or => a.noWrap .unsigned ∧ b.noWrap .unsigned ∧ reader.Fits 32
        ((a.toInt env value lane .unsigned).toNat ||| (b.toInt env value lane .unsigned).toNat : Nat)
    | .shl => a.noWrap reader ∧ b.noWrap .unsigned ∧ reader.Fits 32
        (a.toInt env value lane reader * 2 ^ ((b.toInt env value lane .unsigned).toNat % 32))
    | .shr => a.noWrap .unsigned ∧ b.noWrap .unsigned ∧ reader.Fits 32
        (a.toInt env value lane .unsigned / 2 ^ ((b.toInt env value lane .unsigned).toNat % 32))
    | .xor => a.noWrap .unsigned ∧ b.noWrap .unsigned ∧ reader.Fits 32
        ((a.toInt env value lane .unsigned).toNat ^^^ (b.toInt env value lane .unsigned).toNat : Nat)
    | .sub => a.noWrap reader ∧ b.noWrap reader ∧
        reader.Fits 32 (a.toInt env value lane reader - b.toInt env value lane reader)
    | .sar => a.noWrap .signed ∧ b.noWrap .unsigned ∧ reader.Fits 32
        (a.toInt env value lane .signed / 2 ^ ((b.toInt env value lane .unsigned).toNat % 32))
  | .app2 (.lanes (.divide op)) a b => a.noWrap .signed ∧ b.noWrap .signed ∧ reader.Fits 32
      (match op with
        | .quotient => (a.toInt env value lane .signed).tdiv (b.toInt env value lane .signed)
        | .remainder => (a.toInt env value lane .signed).tmod (b.toInt env value lane .signed))
  | .app2 (.lanes .eq) a b => a.noWrap .unsigned ∧ b.noWrap .unsigned
  | .app2 (.lanes .slt) a b => a.noWrap .signed ∧ b.noWrap .signed
  | .app1 (.lanes .nonzero) a => a.noWrap .unsigned
  | .app3 (.lanes .select) c a b => c.noWrap .unsigned ∧
      if c.toInt env value lane .unsigned = 0 then b.noWrap reader else a.noWrap reader
  | _ => True

end

variable {env : Env} {value : Id → LaneWord} {lane : Fin 64}

theorem check_eq {reader : Reader} {width : Nat} {x r : Int} (h : reader.check width x = some r) :
    x = r ∧ reader.Fits width r := by
  unfold Reader.check at h
  split at h
  · rename_i fits; cases h; exact ⟨rfl, fits⟩
  · cases h

/-- A result in range is read back from bits that are congruent to it. -/
theorem read_of_check {reader : Reader} {width : Nat} (positive : 0 < width) {x r : Int}
    {bits : BitVec width} (same : bits = BitVec.ofInt width x)
    (h : reader.check width x = some r) : reader.read bits = r := by
  obtain ⟨rfl, fits⟩ := check_eq h
  rw [same, Reader.read_ofInt positive fits]

theorem ofInt_shl (x : Int) (n : Nat) (width : Nat) :
    BitVec.ofInt width x <<< n = BitVec.ofInt width (x * 2 ^ n) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, BitVec.ofInt_mul]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_twoPow, BitVec.toNat_ofInt]
  have : ((2 : Int) ^ n) = ((2 ^ n : Nat) : Int) := by push_cast; rfl
  rw [this, ← Int.natCast_mod, Int.toNat_natCast]

theorem read_unsigned {width : Nat} {bits : BitVec width} {r : Int}
    (h : Reader.unsigned.read bits = r) : bits.toNat = r.toNat := by
  subst h; simp [Reader.read]

theorem ofInt_shr {width : Nat} (bits : BitVec width) (n : Nat) :
    bits >>> n = BitVec.ofInt width ((bits.toNat : Int) / 2 ^ n) := by
  apply BitVec.eq_of_toNat_eq
  have : ((bits.toNat : Int) / 2 ^ n) = ((bits.toNat / 2 ^ n : Nat) : Int) := by push_cast; rfl
  rw [this, BitVec.ofInt_natCast, BitVec.toNat_ofNat, BitVec.toNat_ushiftRight,
    Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) bits.isLt)]

theorem ofInt_sar {width : Nat} (bits : BitVec width) (n : Nat) :
    bits.sshiftRight n = BitVec.ofInt width (bits.toInt / 2 ^ n) := by
  have := Int.shiftRight_eq_div_pow bits.toInt n
  push_cast at this
  rw [← this, ← BitVec.toInt_sshiftRight, BitVec.ofInt_toInt]

theorem ofInt_sdiv {width : Nat} (a b : BitVec width) :
    a.sdiv b = BitVec.ofInt width (a.toInt.tdiv b.toInt) := by
  rw [← BitVec.ofInt_toInt (x := a.sdiv b), BitVec.toInt_sdiv]
  exact BitVec.eq_of_toInt_eq (by simp [BitVec.toInt_ofInt])

theorem ofInt_srem {width : Nat} (a b : BitVec width) :
    a.srem b = BitVec.ofInt width (a.toInt.tmod b.toInt) := by
  rw [← BitVec.ofInt_toInt (x := a.srem b), BitVec.toInt_srem]

theorem pair_halves (bits : BitVec 64) : pair (half false bits) (half true bits) = bits := by
  apply BitVec.eq_of_getLsbD_eq
  intro index lt
  simp only [pair, half, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases low : index < 32
  · simp [low]
  · simp [low, show index - 32 < 32 by omega, show 32 + (index - 32) = index by omega]

/-- Where `toInt?` gives a value, the bits of the term read as that value. -/
theorem toInt?_eval {reader : Reader} {term : Term} {r : Int}
    (h : term.toInt? env value lane reader = some r) :
    reader.read (term.eval env value lane) = r := by
  induction term generalizing reader r with
  | ref id => simpa [toInt?] using h
  | app0 op => simpa [toInt?] using h
  | app1 op a iha =>
    unfold toInt? at h
    split at h
    all_goals first | (rename_i eq; cases eq) | skip
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      have := read_unsigned (iha hx)
      cases h
      simp only [Term.eval, Op.eval, LaneOp.eval, List.map, Reader.read_flag]
      have zero : (a.eval env value lane != 0) = !decide (x = 0) := by
        have back := Reader.ofInt_read .unsigned (a.eval env value lane)
        rw [iha hx] at back
        by_cases h0 : x = 0
        · subst h0; rw [← back]; rfl
        · have : a.eval env value lane ≠ 0 := by
            intro none
            have := iha hx
            rw [none] at this
            exact h0 (by rw [← this]; rfl)
          simpa [h0] using this
      rw [zero]
      by_cases h0 : x = 0 <;> simp [h0]
    · simpa using h
  | app2 op a b iha ihb =>
    unfold toInt? at h
    split at h
    all_goals first | (rename_i eq; cases eq) | skip
    · rename_i op
      have back : ∀ {reader : Reader} {x : Int} {t : Term},
          reader.read (t.eval env value lane) = x →
          t.eval env value lane = BitVec.ofInt 32 x := fun eq => by
        rw [← eq, Reader.ofInt_read]
      simp only [Term.eval, Op.eval, LaneOp.eval, List.map]
      cases op <;> dsimp only at h <;>
        obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h <;>
        obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h <;>
        refine read_of_check (by decide) ?_ h <;> simp only [BinOp.eval]
      · rw [back (iha hx), back (ihb hy), BitVec.ofInt_add]
      · rw [back (iha hx), back (ihb hy), BitVec.ofInt_mul]
      · rw [← read_unsigned (iha hx), ← read_unsigned (ihb hy), BitVec.ofInt_natCast,
          ← BitVec.toNat_and, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · rw [← read_unsigned (iha hx), ← read_unsigned (ihb hy), BitVec.ofInt_natCast,
          ← BitVec.toNat_or, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · rw [read_unsigned (ihb hy), back (iha hx), ofInt_shl]
      · rw [read_unsigned (ihb hy), ofInt_shr, ← iha hx]; rfl
      · rw [← read_unsigned (iha hx), ← read_unsigned (ihb hy), BitVec.ofInt_natCast,
          ← BitVec.toNat_xor, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      · rw [back (iha hx), back (ihb hy), sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
          ← BitVec.sub_eq_add_neg]
      · rw [read_unsigned (ihb hy), ofInt_sar, ← iha hx]; rfl
    · rename_i op
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      refine read_of_check (by decide) ?_ h
      simp only [Term.eval, Op.eval, LaneOp.eval, List.map]
      rw [← iha hx, ← ihb hy]
      cases op
      · exact (ofInt_sdiv _ _)
      · exact (ofInt_srem _ _)
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp only [Term.eval, Op.eval, LaneOp.eval, List.map, Reader.read_flag, beq_iff_eq]
      refine if_congr ?_ rfl rfl
      rw [← iha hx, ← ihb hy]
      simp only [Reader.read, Int.ofNat_inj]
      exact BitVec.toNat_inj.symm
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      simp only [Term.eval, Op.eval, LaneOp.eval, List.map, Reader.read_flag,
        BitVec.slt_iff_toInt_lt]
      rw [← iha hx, ← ihb hy]
      rfl
    · simpa using h
  | app3 op c a b ihc iha ihb =>
    unfold toInt? at h
    split at h
    all_goals first | (rename_i eq; cases eq) | skip
    · obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      have zero : c.eval env value lane = 0 ↔ x = 0 := by
        have := ihc hx
        constructor
        · intro none; rw [none] at this; rw [← this]; rfl
        · intro none
          rw [← Reader.ofInt_read .unsigned (c.eval env value lane), this, none]; rfl
      simp only [Term.eval, Op.eval, LaneOp.eval, List.map]
      split at h
      · rename_i none; rw [ite_eq_left (zero.mpr none)]; exact ihb h
      · rename_i some; rw [ite_eq_right (mt zero.mp some)]; exact iha h
    · simpa using h
  | app4 op a b c d => simpa [toInt?] using h

/-- Where nothing wraps, `toInt?` gives `toInt`. -/
theorem toInt?_of_noWrap {reader : Reader} {term : Term} (h : term.noWrap env value lane reader) :
    term.toInt? env value lane reader = some (term.toInt env value lane reader) := by
  induction term generalizing reader with
  | ref id => rfl
  | app0 op => rfl
  | app1 op a iha =>
    unfold noWrap at h
    split at h
    all_goals first | (rename_i eq; cases eq) | skip
    · simp [toInt?, toInt, iha h]
    · unfold toInt? toInt
      split <;> first | rfl | simp_all
  | app2 op a b iha ihb =>
    unfold noWrap at h
    split at h
    all_goals first | (rename_i eq; cases eq) | skip
    · rename_i op
      cases op <;> obtain ⟨ha, hb, fits⟩ := h <;>
        simp [toInt?, toInt, iha ha, ihb hb, Reader.check, fits]
    · rename_i op
      obtain ⟨ha, hb, fits⟩ := h
      cases op <;> simp_all [toInt?, toInt, iha ha, ihb hb, Reader.check]
    · simp [toInt?, toInt, iha h.1, ihb h.2]
    · simp [toInt?, toInt, iha h.1, ihb h.2]
    · unfold toInt? toInt
      split <;> first | rfl | simp_all
  | app3 op c a b ihc iha ihb =>
    unfold noWrap at h
    split at h
    all_goals first | (rename_i eq; cases eq) | skip
    · obtain ⟨hc, h⟩ := h
      simp only [toInt?, toInt, ihc hc, Option.bind_some]
      split at h
      · rename_i zero; simp only [zero, ite_true]; exact ihb h
      · rename_i zero; simp only [zero, ite_false]; exact iha h
    · unfold toInt? toInt
      split <;> first | rfl | simp_all
  | app4 op a b c d => rfl

/-- Where nothing wraps, the bits of the term read as `toInt`. -/
theorem eval_of_noWrap {reader : Reader} {term : Term} (h : term.noWrap env value lane reader) :
    reader.read (term.eval env value lane) = term.toInt env value lane reader :=
  toInt?_eval (toInt?_of_noWrap h)

section Pairs

variable (env : Env) (value : Id → LaneWord) (lane : Fin 64)

/-- The bits of a pair of terms. -/
def pairBits (low high : Term) : BitVec 64 := pair (low.eval env value lane) (high.eval env value lane)

/-- The two halves of one 64-bit operation, with its operands. -/
def wide? (low high : Term) : Option (WideOp × (Term × Term) × (Term × Term)) :=
  match low, high with
  | .app4 (.lanes (.wide op false)) a0 a1 b0 b1, high =>
    if high = .app4 (.lanes (.wide op true)) a0 a1 b0 b1 then some (op, (a0, a1), (b0, b1)) else none
  | _, _ => none

/-- `toInt?` for a pair, low half first. A pair with a zero high half is read from its low half. The
depth bounds the nesting of 64-bit operations. Below it, bits are read. -/
def toInt64? : (depth : Nat) → Reader → Term → Term → Option Int
  | 0, reader, low, high => some (reader.read (pairBits env value lane low high))
  | depth + 1, reader, low, high =>
    match wide? low high with
    | some (.add, a, b) => (toInt64? depth reader a.1 a.2).bind fun x =>
        (toInt64? depth reader b.1 b.2).bind fun y => reader.check 64 (x + y)
    | some (.shl, a, b) => (toInt64? depth reader a.1 a.2).bind fun x =>
        (toInt64? depth .unsigned b.1 b.2).bind fun n => reader.check 64 (x * 2 ^ (n.toNat % 64))
    | some (.shr, a, b) => (toInt64? depth .unsigned a.1 a.2).bind fun x =>
        (toInt64? depth .unsigned b.1 b.2).bind fun n => reader.check 64 (x / 2 ^ (n.toNat % 64))
    | some (.sar, a, b) => (toInt64? depth .signed a.1 a.2).bind fun x =>
        (toInt64? depth .unsigned b.1 b.2).bind fun n => reader.check 64 (x / 2 ^ (n.toNat % 64))
    | none =>
      if high = .app0 (.const 0) then low.toInt? env value lane .unsigned
      else some (reader.read (pairBits env value lane low high))

/-- `toInt` for a pair. -/
def toInt64 : (depth : Nat) → Reader → Term → Term → Int
  | 0, reader, low, high => reader.read (pairBits env value lane low high)
  | depth + 1, reader, low, high =>
    match wide? low high with
    | some (.add, a, b) => toInt64 depth reader a.1 a.2 + toInt64 depth reader b.1 b.2
    | some (.shl, a, b) =>
      toInt64 depth reader a.1 a.2 * 2 ^ ((toInt64 depth .unsigned b.1 b.2).toNat % 64)
    | some (.shr, a, b) =>
      toInt64 depth .unsigned a.1 a.2 / 2 ^ ((toInt64 depth .unsigned b.1 b.2).toNat % 64)
    | some (.sar, a, b) =>
      toInt64 depth .signed a.1 a.2 / 2 ^ ((toInt64 depth .unsigned b.1 b.2).toNat % 64)
    | none =>
      if high = .app0 (.const 0) then low.toInt env value lane .unsigned
      else reader.read (pairBits env value lane low high)

/-- `noWrap` for a pair. -/
def noWrap64 : (depth : Nat) → Reader → Term → Term → Prop
  | 0, _, _, _ => True
  | depth + 1, reader, low, high =>
    match wide? low high with
    | some (.add, a, b) => noWrap64 depth reader a.1 a.2 ∧ noWrap64 depth reader b.1 b.2 ∧
        reader.Fits 64
          (toInt64 env value lane depth reader a.1 a.2 + toInt64 env value lane depth reader b.1 b.2)
    | some (.shl, a, b) => noWrap64 depth reader a.1 a.2 ∧ noWrap64 depth .unsigned b.1 b.2 ∧
        reader.Fits 64 (toInt64 env value lane depth reader a.1 a.2 *
          2 ^ ((toInt64 env value lane depth .unsigned b.1 b.2).toNat % 64))
    | some (.shr, a, b) => noWrap64 depth .unsigned a.1 a.2 ∧ noWrap64 depth .unsigned b.1 b.2 ∧
        reader.Fits 64 (toInt64 env value lane depth .unsigned a.1 a.2 /
          2 ^ ((toInt64 env value lane depth .unsigned b.1 b.2).toNat % 64))
    | some (.sar, a, b) => noWrap64 depth .signed a.1 a.2 ∧ noWrap64 depth .unsigned b.1 b.2 ∧
        reader.Fits 64 (toInt64 env value lane depth .signed a.1 a.2 /
          2 ^ ((toInt64 env value lane depth .unsigned b.1 b.2).toNat % 64))
    | none => high = .app0 (.const 0) → low.noWrap env value lane .unsigned

variable {env value lane}

theorem wide?_bits {low high : Term} {op : WideOp} {a b : Term × Term}
    (h : wide? low high = some (op, a, b)) : pairBits env value lane low high =
      op.eval (pairBits env value lane a.1 a.2) (pairBits env value lane b.1 b.2) := by
  unfold wide? at h
  split at h
  · split at h
    · rename_i same
      cases h
      subst same
      simp only [pairBits, Term.eval, Op.eval, LaneOp.eval, List.map]
      exact pair_halves _
    · cases h
  · cases h

/-- A pair with a zero high half has the value of its low half, in both readings. -/
theorem read_zero_high (reader : Reader) (low : Word) :
    reader.read (pair low 0) = Reader.unsigned.read low := by
  have nat : (pair low 0).toNat = low.toNat := by
    rw [pair, BitVec.toNat_append]; simp
  cases reader with
  | unsigned => simp only [Reader.read, nat]
  | signed =>
    simp only [Reader.read]
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [nat]; have := low.isLt; omega), nat]

theorem toInt64?_eval : ∀ {depth : Nat} {reader : Reader} {low high : Term} {r : Int},
    toInt64? env value lane depth reader low high = some r →
      reader.read (pairBits env value lane low high) = r := by
  intro depth
  induction depth with
  | zero => intro reader low high r h; simpa [toInt64?] using h
  | succ depth ih =>
    intro reader low high r h
    have back : ∀ {reader : Reader} {x : Int} {t : Term × Term},
        reader.read (pairBits env value lane t.1 t.2) = x →
        pairBits env value lane t.1 t.2 = BitVec.ofInt 64 x := fun eq => by
      rw [← eq, Reader.ofInt_read]
    unfold toInt64? at h
    split at h
    · rename_i a b found
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      refine read_of_check (by decide) ?_ h
      rw [wide?_bits found, back (ih hx), back (ih hy), BitVec.ofInt_add]; rfl
    · rename_i a b found
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      refine read_of_check (by decide) ?_ h
      rw [wide?_bits found]
      simp only [WideOp.eval]
      rw [read_unsigned (ih hy), back (ih hx), ofInt_shl]
    · rename_i a b found
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      refine read_of_check (by decide) ?_ h
      rw [wide?_bits found]
      simp only [WideOp.eval]
      rw [read_unsigned (ih hy), ofInt_shr, ← ih hx]; rfl
    · rename_i a b found
      obtain ⟨x, hx, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.mp h
      refine read_of_check (by decide) ?_ h
      rw [wide?_bits found]
      simp only [WideOp.eval]
      rw [read_unsigned (ih hy), ofInt_sar, ← ih hx]; rfl
    · split at h
      · rename_i zero
        subst zero
        rw [← toInt?_eval h]
        exact read_zero_high reader _
      · cases h; rfl

theorem toInt64?_of_noWrap64 : ∀ {depth : Nat} {reader : Reader} {low high : Term},
    noWrap64 env value lane depth reader low high →
      toInt64? env value lane depth reader low high =
        some (toInt64 env value lane depth reader low high) := by
  intro depth
  induction depth with
  | zero => intro reader low high _; rfl
  | succ depth ih =>
    intro reader low high h
    unfold noWrap64 at h
    unfold toInt64? toInt64
    split at h <;> rename_i found
    · simp [ih h.1, ih h.2.1, Reader.check, h.2.2]
    · simp [ih h.1, ih h.2.1, Reader.check, h.2.2]
    · simp [ih h.1, ih h.2.1, Reader.check, h.2.2]
    · simp [ih h.1, ih h.2.1, Reader.check, h.2.2]
    · split
      · rename_i zero; exact toInt?_of_noWrap (h zero)
      · rfl

/-- Where nothing wraps, the bits of the pair read as `toInt64`. -/
theorem eval_of_noWrap64 {depth : Nat} {reader : Reader} {low high : Term}
    (h : noWrap64 env value lane depth reader low high) :
    reader.read (pairBits env value lane low high) = toInt64 env value lane depth reader low high :=
  toInt64?_eval (toInt64?_of_noWrap64 h)

end Pairs

end Term

end AMDGPU.Symbolic
