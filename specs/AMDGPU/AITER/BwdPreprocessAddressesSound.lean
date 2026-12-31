import AMDGPU.AITER.BwdPreprocessAddresses
import AMDGPU.AITER.BwdPreprocessServed
import AMDGPU.Symbolic.MetaTheory.Linear

/-!
The linear forms of `BwdPreprocessAddresses` have the values of the source for a launch. `AtEntry` is
the state of a wave where the symbolic run starts, after the code that loads the preloaded arguments.
From it follow the values of all atoms (`uniform_holds`), the element index of a load (`input_value`),
the index of a `Delta` entry (`delta_value`) and the row mask (`mask_value`).
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses.Shape

open Symbolic Symbolic.Checked Shared

/-- Workgroup ids by axis. -/
structure Ids where
  x : Nat
  batch : Nat
  head : Nat

def Ids.get (g : Ids) : Nat → Nat
  | 0 => g.x | 1 => g.batch | _ => g.head

/-- A dword of the kernarg segment. -/
def word (l : Launch) (index : Nat) : Word := l.memory.read (l.kernarg.toNat + 4 * index)

variable (s : Shape) (l : Launch) (g : Ids)

/-- `cu_seqlens_q + batch` as the kernel receives it. -/
def rows : Nat := (pair (word l s.offsets) (word l (s.offsets + 1))).toNat + 4 * g.batch

/-- Atoms that are no products. -/
def base (atom : Nat) : Word :=
  if atom < 100 then word l atom
  else if atom < 110 then BitVec.ofNat 32 (g.get (atom - 100))
  else l.memory.read (s.rows l g + 4 * (atom - 110))

def atoms (atom : Nat) : Word :=
  if atom < 1000 then s.base l g atom
  else s.base l g ((atom - 1000) / 200) * s.base l g ((atom - 1000) % 200)

/-- A wave of a workgroup where the symbolic run starts. -/
structure AtEntry (env : Env) (wave : Nat) : Prop where
  kernarg : pair (env.regs.sgpr 0) (env.regs.sgpr 1) = l.kernarg
  preloaded : ∀ k : Nat, k < s.preloaded → env.regs.sgpr (2 + k) = word l k
  ids : ∀ axis : Nat, axis < 3 → env.regs.sgpr (2 + s.preloaded + axis) = BitVec.ofNat 32 (g.get axis)
  items : ∀ lane : Fin 64, (env.regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * wave + lane)
  global : env.global = l.memory
  batch : g.batch < 2 ^ 16
  /-- `cu_seqlens_q` ends below address `2^64`. -/
  rows : s.varlen = true → s.rows l g < 2 ^ 64

variable {s l g} {env : Env} {wave : Nat} {G : Graph}

theorem atoms_product (a b c : Nat) (h : product a b = some c) :
    s.atoms l g a * s.atoms l g b = s.atoms l g c := by
  unfold product at h
  split at h
  · rename_i small
    cases h
    have least : min a b < 200 := by omega
    have most : max a b < 200 := by omega
    have first : (1000 + 200 * min a b + max a b - 1000) / 200 = min a b := by omega
    have second : (1000 + 200 * min a b + max a b - 1000) % 200 = max a b := by omega
    unfold atoms
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), first, second]
    rcases Nat.le_total a b with le | le
    · rw [min_eq_left le, max_eq_right le]
    · rw [min_eq_right le, max_eq_left le, mul_comm]
  · cases h

theorem const_value (wf : G.Wf) {id value : Nat} (h : (G.const? id == some value) = true)
    (lane : Fin 64) : G.value env id lane = BitVec.ofNat 32 value := by
  have h := eq_of_beq h
  unfold Graph.const? at h
  split at h
  · rename_i found; cases h; rw [Graph.value_of_get env wf found]; rfl
  · cases h

theorem argument_value (wf : G.Wf) (entry : s.AtEntry l g env wave) (small : s.preloaded ≤ 16)
    {id index : Nat} (h : s.argument G id = some index) :
    index < 100 ∧ ∀ lane, G.value env id lane = word l index := by
  unfold argument at h
  split at h
  · rename_i sgpr found
    split at h
    · rename_i inside
      cases h
      unfold SReg at *
      refine ⟨by omega, fun lane => ?_⟩
      rw [Graph.value_of_get env wf found]
      change env.regs.sgpr sgpr = _
      rw [← entry.preloaded _ (by omega), Nat.add_sub_cancel' inside.1]
    · cases h
  · rename_i delta low high offset found
    split at h
    · rename_i checks
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq (α := Nat)] at checks
      obtain ⟨⟨⟨⟨first, second⟩, zero⟩, multiple⟩, bound⟩ := checks
      refine ⟨by omega, fun lane => ?_⟩
      rw [Graph.value_of_get env wf found]
      change env.global.read ((pair (G.value env low lane) (G.value env high lane)).toNat +
        (G.value env offset lane).toNat + delta) = _
      rw [G.isSgpr_value env wf first, G.isSgpr_value env wf second, const_value wf zero,
        entry.kernarg, entry.global]
      unfold word
      congr 1
      change _ + 0 + delta = _
      omega
    · cases h
  · cases h

theorem pair_toNat (low high : Word) : (pair low high).toNat = high.toNat * 2 ^ 32 + low.toNat := by
  unfold pair
  rw [BitVec.toNat_append, Nat.shiftLeft_eq, Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt low.isLt,
    Nat.mul_comm]

/-- The sum with a carry is the pointer to the row's offsets. -/
theorem pointer_sum (low high : Word) (batch : Nat) (small : batch < 2 ^ 16)
    (fits : (pair low high).toNat + 4 * batch < 2 ^ 64) :
    (pair (low + BitVec.ofNat 32 batch <<< 2)
      (addCarryValue false false high (half true ((pair (BitVec.ofNat 32 batch) 0) <<< 2))
        (flag (Lowering.Ops.addcU32 low (BitVec.ofNat 32 batch <<< 2) false).2 != 0))).toNat =
      (pair low high).toNat + 4 * batch := by
  have value : (BitVec.ofNat 32 batch).toNat = batch := by
    rw [BitVec.toNat_ofNat]; omega
  have shifted : (BitVec.ofNat 32 batch <<< 2).toNat = 4 * batch := by
    rw [BitVec.toNat_shiftLeft, value, Nat.shiftLeft_eq]; omega
  have upper : half true ((pair (BitVec.ofNat 32 batch) 0) <<< 2) = 0 := by
    apply BitVec.eq_of_toNat_eq
    unfold half
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_shiftLeft, pair_toNat, value]
    simp only [if_true, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    change (0 * 2 ^ 32 + batch) * 2 ^ 2 % 2 ^ 64 / 2 ^ 32 % 2 ^ 32 = 0
    omega
  have bit : ∀ b : Bool, (flag b != 0) = b := by decide
  rw [pair_toNat] at fits
  rw [upper, bit, pair_toNat, pair_toNat]
  unfold addCarryValue Lowering.Ops.addcU32
  dsimp only
  have lowBound := low.isLt
  have zero : (0 : Word).toNat = 0 := rfl
  have highBound := high.isLt
  rw [BitVec.toNat_add, shifted]
  simp only [Bool.false_eq_true, if_false, Bool.toNat_false, Nat.add_zero, shifted, zero,
    BitVec.toNat_ofNat]
  by_cases carries : 2 ^ 32 ≤ low.toNat + 4 * batch
  · simp only [carries, decide_true, Bool.toNat_true]; omega
  · simp only [carries, decide_false, Bool.toNat_false]; omega

theorem rowPointer_value (wf : G.Wf) (entry : s.AtEntry l g env wave) (small : s.preloaded ≤ 16)
    (varlen : s.varlen = true) {low high : Id} (h : s.rowPointer G low high = true) (lane : Fin 64) :
    (pair (G.value env low lane) (G.value env high lane)).toNat = s.rows l g := by
  unfold rowPointer at h
  split at h
  · rename_i pointer shifted upper shiftedUpper carry atLow atHigh
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨first, second⟩, h⟩ := h
    split at h
    · rename_i batch two batch' sign two' zero pointer' shifted' old atShifted atUpper atCarry
      simp only [Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨⟨⟨⟨isBatch, same⟩, samePointer⟩, sameShifted⟩, isTwo⟩, isTwo'⟩, isZero⟩, h⟩ := h
      split at h
      · rename_i batch'' bits atSign
        simp only [Bool.and_eq_true] at h
        obtain ⟨same', thirtyOne⟩ := h
        obtain rfl := eq_of_beq same
        obtain rfl := eq_of_beq same'
        obtain rfl := eq_of_beq samePointer
        obtain rfl := eq_of_beq sameShifted
        have batchValue : G.value env batch'' lane = BitVec.ofNat 32 g.batch := by
          rw [G.isSgpr_value env wf isBatch]
          have := entry.ids 1 (by omega)
          rwa [show 2 + s.preloaded + 1 = 3 + s.preloaded by omega] at this
        have batchSmall := entry.batch
        have signValue : G.value env sign lane = 0 := by
          rw [Graph.value_of_get env wf atSign]
          change (G.value env batch'' lane).sshiftRight ((G.value env bits lane).toNat % 32) = 0
          rw [batchValue, const_value wf thirtyOne]
          have positive : (BitVec.ofNat 32 g.batch).msb = false := by
            rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat]
            exact decide_eq_false (by omega)
          rw [BitVec.sshiftRight_eq_of_msb_false positive]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
          change g.batch % 2 ^ 32 / 2 ^ 31 = 0
          omega
        have shiftedValue : G.value env shifted' lane = BitVec.ofNat 32 g.batch <<< 2 := by
          rw [Graph.value_of_get env wf atShifted]
          change G.value env batch'' lane <<< ((G.value env two lane).toNat % 32) = _
          rw [batchValue, const_value wf isTwo]
          rfl
        have carryValue : G.value env carry lane =
            flag (Lowering.Ops.addcU32 (word l s.offsets) (BitVec.ofNat 32 g.batch <<< 2) false).2 := by
          rw [Graph.value_of_get env wf atCarry]
          change flag (Lowering.Ops.addcU32 (G.value env pointer' lane) (G.value env shifted' lane) false).2 = _
          rw [(argument_value wf entry small (eq_of_beq first)).2, shiftedValue]
        have upperValue : G.value env shiftedUpper lane =
            half true ((pair (BitVec.ofNat 32 g.batch) 0) <<< 2) := by
          rw [Graph.value_of_get env wf atUpper]
          change half true (pair (G.value env batch'' lane) (G.value env sign lane) <<<
            ((pair (G.value env two' lane) (G.value env zero lane)).toNat % 64)) = _
          rw [batchValue, signValue, const_value wf isTwo', const_value wf isZero]
          rfl
        have lowValue : G.value env low lane = word l s.offsets + BitVec.ofNat 32 g.batch <<< 2 := by
          rw [Graph.value_of_get env wf atLow]
          change G.value env pointer' lane + G.value env shifted' lane = _
          rw [(argument_value wf entry small (eq_of_beq first)).2, shiftedValue]
        have highValue : G.value env high lane = addCarryValue false false (word l (s.offsets + 1))
            (half true ((pair (BitVec.ofNat 32 g.batch) 0) <<< 2))
            (flag (Lowering.Ops.addcU32 (word l s.offsets) (BitVec.ofNat 32 g.batch <<< 2) false).2 != 0) := by
          rw [Graph.value_of_get env wf atHigh]
          change addCarryValue false false (G.value env upper lane) (G.value env shiftedUpper lane)
            (G.value env carry lane != 0) = _
          rw [(argument_value wf entry small (eq_of_beq second)).2, upperValue, carryValue]
        rw [lowValue, highValue]
        exact pointer_sum _ _ _ batchSmall (entry.rows varlen)
      · cases h
    · cases h
  · cases h

/-- The linear forms stand for the values that the launch gives the program's nodes. -/
theorem uniform_holds (wf : G.Wf) (small : s.preloaded ≤ 16) (entry : s.AtEntry l g env wave) :
    (s.uniform G wave).Holds (s.atoms l g) G env where
  item := entry.items
  product := atoms_product
  node := by
    intro id x h lane
    have single : ∀ atom, Affine.value (s.atoms l g) ⟨0, [(atom, 1)]⟩ = s.atoms l g atom := by
      intro atom; rw [Affine.value_term]; exact BitVec.one_mul _
    change s.node G id = some x at h
    unfold node at h
    split at h
    · rename_i index found
      cases h
      obtain ⟨bound, value⟩ := argument_value wf entry small found
      rw [single, value]
      unfold atoms base
      rw [if_pos (by omega), if_pos bound]
    · split at h
      · rename_i index found
        split at h
        · rename_i inside
          cases h
          unfold SReg at *
          rw [single, Graph.value_of_get env wf found]
          change env.regs.sgpr index = _
          have := entry.ids (index - 2 - s.preloaded) (by omega)
          rw [show 2 + s.preloaded + (index - 2 - s.preloaded) = index by omega] at this
          rw [this]
          unfold atoms base group
          rw [if_pos (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
        · cases h
      · rename_i delta low high offset found
        split at h
        · rename_i checks
          simp only [Bool.and_eq_true] at checks
          obtain ⟨⟨varlen, pointer⟩, zero⟩ := checks
          have value : G.value env id lane = l.memory.read (s.rows l g + delta) := by
            rw [Graph.value_of_get env wf found]
            change env.global.read ((pair (G.value env low lane) (G.value env high lane)).toNat +
              (G.value env offset lane).toNat + delta) = _
            rw [rowPointer_value wf entry small varlen pointer, const_value wf zero, entry.global]
            rfl
          split at h
          · rename_i first; cases h; rw [single, value, first]; rfl
          · split at h
            · rename_i second; cases h; rw [single, value, second]; rfl
            · cases h
        · cases h
      · cases h

/-! ### The forms of the source -/

theorem times_value {x y : Affine} (small : (x.expand product y).isSome = true) :
    (times x y).value (s.atoms l g) = x.value (s.atoms l g) * y.value (s.atoms l g) := by
  obtain ⟨z, found⟩ := Option.isSome_iff_exists.mp small
  unfold times
  rw [found]
  change z.tidy.value _ = _
  rw [Affine.value_tidy, Affine.value_expand atoms_product found]

theorem atom_value (atom coefficient : Nat) :
    Affine.value (s.atoms l g) ⟨0, [(atom, coefficient)]⟩ =
      BitVec.ofNat 32 coefficient * s.atoms l g atom := Affine.value_term _ _

theorem constant_value (constant : Nat) :
    Affine.value (s.atoms l g) ⟨constant, []⟩ = BitVec.ofNat 32 constant := rfl

/-- A row of the batch: its number in the sequence is `x * PRE_BLOCK + m`. -/
def rowOf (m : Nat) : Launch.Row := ⟨g.batch, g.head, g.x * s.preBlock + m⟩

/-- `q_start`, or 0 for a dense batch, as the kernel has it. -/
def startWord : Word := if s.varlen then s.atoms l g qStart else 0

theorem packedRow_value (m : Nat) : (s.packedRow m).value (s.atoms l g) =
    s.startWord (l := l) (g := g) + BitVec.ofNat 32 (g.x * s.preBlock + m) := by
  have plain : (s.row m).value (s.atoms l g) = BitVec.ofNat 32 (g.x * s.preBlock + m) := by
    unfold row
    rw [Affine.value_tidy, Affine.value_add, constant_value, atom_value]
    change _ + BitVec.ofNat 32 s.preBlock * BitVec.ofNat 32 g.x = _
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    ring
  unfold packedRow startWord
  split
  · rw [Affine.value_add, plain, atom_value]
    rw [show BitVec.ofNat 32 1 = 1 from rfl, one_mul, add_comm]
  · rw [plain]; exact (zero_add _).symm

theorem atom_insert (atom coefficient : Nat) (terms : List (Nat × Nat)) :
    ∀ term ∈ Affine.insert atom coefficient terms, term.1 = atom ∨ ∃ old ∈ terms, term.1 = old.1 := by
  induction terms with
  | nil => intro term member; unfold Affine.insert at member; split at member <;> simp_all
  | cons head rest ih =>
    intro term member
    unfold Affine.insert at member
    split at member
    · split at member
      · exact .inr ⟨term, List.mem_cons_of_mem _ member, rfl⟩
      · rcases List.mem_cons.mp member with rfl | member
        · exact .inl rfl
        · exact .inr ⟨term, List.mem_cons_of_mem _ member, rfl⟩
    · split at member
      · split at member
        · exact .inr ⟨term, member, rfl⟩
        · rcases List.mem_cons.mp member with rfl | member
          · exact .inl rfl
          · exact .inr ⟨term, member, rfl⟩
      · rcases List.mem_cons.mp member with rfl | member
        · exact .inr ⟨_, List.mem_cons_self, rfl⟩
        · rcases ih term member with same | ⟨old, member, same⟩
          · exact .inl same
          · exact .inr ⟨old, List.mem_cons_of_mem _ member, same⟩

theorem atoms_folded {terms start : List (Nat × Nat)} (value : Nat × Nat → Nat)
    (first : ∀ term ∈ terms, term.1 < 200) (second : ∀ term ∈ start, term.1 < 200) :
    ∀ term ∈ terms.foldr (fun term rest => Affine.insert term.1 (value term) rest) start,
      term.1 < 200 := by
  induction terms with
  | nil => exact second
  | cons head rest ih =>
    intro term member
    rcases atom_insert _ _ _ term member with same | ⟨old, member, same⟩
    · rw [same]; exact first head List.mem_cons_self
    · rw [same]; exact ih (fun term member => first term (List.mem_cons_of_mem _ member)) old member

theorem packedRow_atoms (m : Nat) : ∀ term ∈ (s.packedRow m).terms, term.1 < 200 := by
  have plain : ∀ term ∈ (s.row m).terms, term.1 < 200 := by
    refine atoms_folded (fun term => term.2 % 2 ^ 32) ?_ (by simp)
    exact atoms_folded (fun term => term.2) (by simp) (by simp [group])
  unfold packedRow
  split
  · exact atoms_folded (fun term => term.2) plain (by simp [qStart])
  · exact plain

theorem expands (x : Affine) (b : Nat) (bound : b < 200) (each : ∀ term ∈ x.terms, term.1 < 200) :
    (x.expand product ⟨0, [(b, 1)]⟩).isSome = true := by
  obtain ⟨constant, terms⟩ := x
  unfold Affine.expand
  dsimp only at each ⊢
  induction terms with
  | nil => rfl
  | cons head rest ih =>
    obtain ⟨y, found⟩ := Option.isSome_iff_exists.mp
      (ih fun term member => each term (List.mem_cons_of_mem _ member))
    rw [List.foldr_cons, found]
    have := each head List.mem_cons_self
    simp [Affine.timesAtom, product, this, bound]

theorem argument_atom {index : Nat} (bound : index < 100) : s.atoms l g index = word l index := by
  unfold atoms base; rw [if_pos (by omega), if_pos bound]

/-- The byte offset of element `d` of row `m`, with three strides in the arguments from `first` on. -/
theorem input_value (first m d : Nat) (small : first + 2 < 100) :
    (s.input first m d).value (s.atoms l g) =
      2 * (BitVec.ofNat 32 g.batch * word l first + BitVec.ofNat 32 g.head * word l (first + 1) +
        (s.startWord (l := l) (g := g) + BitVec.ofNat 32 (g.x * s.preBlock + m)) * word l (first + 2) +
        BitVec.ofNat 32 d) := by
  unfold input
  dsimp only
  rw [Affine.value_tidy, Affine.value_scale, Affine.value_add, Affine.value_add, Affine.value_add,
    times_value (expands _ _ (by omega) (by simp [group])),
    times_value (expands _ _ (by omega) (by simp [group])),
    times_value (expands _ _ (by omega) (packedRow_atoms m)), packedRow_value]
  simp only [atom_value, constant_value, argument_atom (show first < 100 by omega),
    argument_atom (show first + 1 < 100 by omega), argument_atom small]
  change 2 * ((1 * BitVec.ofNat 32 g.batch * (1 * _) + 1 * BitVec.ofNat 32 g.head * (1 * _)) +
    (_ * (1 * _) + _)) = _
  ring

/-- A stride of `Delta` or a length as the source has it: an argument, or 1. -/
def given (one : Bool) (index : Nat) : Word := if one then 1 else word l index

/-- The byte offset of the `Delta` entry of row `m`. -/
theorem delta_value (m : Nat) (small : s.afterH < 100) :
    (s.delta m).value (s.atoms l g) =
      4 * (BitVec.ofNat 32 g.batch * given (l := l) s.oneB 12 +
        BitVec.ofNat 32 g.head * given (l := l) s.oneH s.afterB +
        (s.startWord (l := l) (g := g) + BitVec.ofNat 32 (g.x * s.preBlock + m))) := by
  have first : ∀ (axis : Nat) (one : Bool) (index : Nat), axis < 10 → index < 100 →
      (times ⟨0, [(group axis, 1)]⟩ (if one then ⟨1, []⟩ else ⟨0, [(index, 1)]⟩)).value (s.atoms l g) =
        s.atoms l g (group axis) * given (l := l) one index := by
    intro axis one index axisSmall bound
    unfold given
    cases one
    · rw [if_neg (by decide), if_neg (by decide),
        times_value (expands _ _ (by omega) (by simp [group]; omega)), atom_value, atom_value,
        argument_atom bound]
      change 1 * _ * (1 * _) = _
      rw [one_mul, one_mul]
    · rw [if_pos rfl, if_pos rfl, times_value (by rfl), atom_value, constant_value]
      change 1 * _ * 1 = _
      rw [one_mul]
  have afterB : s.afterB < 100 := by unfold Shape.afterB; split <;> omega
  unfold delta deltaB deltaH
  rw [Affine.value_tidy, Affine.value_scale, Affine.value_add, Affine.value_add,
    first 1 _ _ (by omega) (by omega), first 2 _ _ (by omega) afterB, packedRow_value]
  rfl

/-- The mask of row `m`, with the number of rows as the source has it. -/
theorem mask_value (m : Nat) (small : s.longest < 100) :
    (s.mask m).holds (s.atoms l g) =
      (BitVec.ofNat 32 (g.x * s.preBlock + m)).slt
        (if s.varlen then s.atoms l g qEnd - s.atoms l g qStart
          else given (l := l) s.oneLongest s.longest) := by
  have plain : (s.row m).value (s.atoms l g) = BitVec.ofNat 32 (g.x * s.preBlock + m) := by
    unfold row
    rw [Affine.value_tidy, Affine.value_add, constant_value, atom_value]
    change _ + BitVec.ofNat 32 s.preBlock * BitVec.ofNat 32 g.x = _
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
    congr 1
    ring
  unfold mask Guard.holds
  dsimp only
  rw [plain]
  congr 1
  unfold given
  split
  · rw [Affine.value_add, atom_value, atom_value]
    change 1 * _ + (-1) * _ = _
    ring
  · split
    · rfl
    · rw [atom_value, argument_atom small]; exact BitVec.one_mul _

/-! ### What an accepted access does -/

/-- The number of rows of the sequence, as the kernel has it. -/
def rowCount (s : Shape) (l : Launch) (g : Ids) : Word :=
  if s.varlen then s.atoms l g qEnd - s.atoms l g qStart else given (l := l) s.oneLongest s.longest

/-- Row `m` of the workgroup is active. -/
def Active (s : Shape) (l : Launch) (g : Ids) (m : Nat) : Prop :=
  (BitVec.ofNat 32 (g.x * s.preBlock + m)).slt (s.rowCount l g) = true

/-- What a launch has to satisfy for the masks. -/
structure Rows (s : Shape) (l : Launch) (g : Ids) : Prop where
  longest : s.longest < 100
  /-- Rows are numbered below `2^31`. -/
  numbered : g.x * s.preBlock + s.preBlock ≤ 2 ^ 31
  blocks : s.blocks = true → s.preBlock % 16 = 0 ∧ (s.rowCount l g).toInt % 16 = 0

theorem slt_row {n : Nat} (small : n < 2 ^ 31) (count : Word) :
    (BitVec.ofNat 32 n).slt count = decide ((n : Int) < count.toInt) := by
  have : (BitVec.ofNat 32 n).toInt = n := by
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
    omega
  rw [BitVec.slt, this]

/-- A guard that the check accepts for row `m` holds exactly if the row is active. -/
theorem guards_active (rows : Rows s l g) {guard : Guard} {m : Nat} (inside : m < s.preBlock)
    (h : s.guards guard m = true) : guard.holds (s.atoms l g) = true ↔ Active s l g m := by
  unfold guards at h
  rw [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, List.any_eq_true] at h
  rcases h with rfl | ⟨blocks, k, member, same⟩
  · rw [mask_value m rows.longest]; rfl
  · obtain rfl := of_decide_eq_true same
    obtain ⟨whole, multiple⟩ := rows.blocks blocks
    have small := List.mem_range.mp member
    have numbered := rows.numbered
    rw [mask_value _ rows.longest]
    unfold Active
    change (BitVec.slt _ (s.rowCount l g) = true) ↔ _
    have aligned : g.x * s.preBlock % 16 = 0 := by rw [Nat.mul_mod, whole]; simp
    rw [slt_row (by omega), slt_row (by omega), decide_eq_true_iff, decide_eq_true_iff]
    omega

/-- The index of element `d` of row `m` in 32 bits, with strides in the arguments from `first` on. -/
def inputIndex (s : Shape) (l : Launch) (g : Ids) (first m d : Nat) : Word :=
  BitVec.ofNat 32 g.batch * word l first + BitVec.ofNat 32 g.head * word l (first + 1) +
    (s.startWord (l := l) (g := g) + BitVec.ofNat 32 (g.x * s.preBlock + m)) * word l (first + 2) +
    BitVec.ofNat 32 d

def deltaIndex (s : Shape) (l : Launch) (g : Ids) (m : Nat) : Word :=
  BitVec.ofNat 32 g.batch * given (l := l) s.oneB 12 +
    BitVec.ofNat 32 g.head * given (l := l) s.oneH s.afterB +
    (s.startWord (l := l) (g := g) + BitVec.ofNat 32 (g.x * s.preBlock + m))

/-- An accepted load of an input reads element `d` of row `m` if the row is active, and lies outside
the buffer otherwise. -/
theorem readInput_sound (rows : Rows s l g) {first : Nat} (small : first + 2 < 100) {masked : Masked}
    {extra size : Nat} {access : Access} (h : s.readInput first masked extra size = some access) :
    match access with
    | .never => records ≤ (masked.value (s.atoms l g)).toNat
    | .row m d => m < s.preBlock ∧ 2 * d + size ≤ 2 * s.headDim ∧
      (Active s l g m →
        masked.value (s.atoms l g) + BitVec.ofNat 32 extra = 2 * s.inputIndex l g first m d) ∧
      (¬Active s l g m → records ≤ (masked.value (s.atoms l g)).toNat) := by
  unfold readInput at h
  split at h
  · rename_i never
    split at h
    · rename_i outside
      cases h
      dsimp only
      unfold Masked.value
      rw [never, if_neg (by simp [Guard.holds])]
      exact outside
    · cases h
  · dsimp only at h
    split at h
    · rename_i checks
      cases h
      obtain ⟨inside, fits, guarded, outside, same⟩ := checks
      have active := guards_active rows inside guarded
      refine ⟨inside, fits, fun holds => ?_, fun holds => ?_⟩
      · unfold inputIndex
        rw [← input_value _ _ _ small, ← same, Affine.value_tidy, Affine.value_add, constant_value]
        unfold Masked.value
        rw [if_pos (active.mpr holds)]
      · unfold Masked.value
        rw [if_neg fun yes => holds (active.mp yes)]
        exact outside
    · cases h
  · cases h

/-- An accepted store of `Delta` writes the entry of row `m` if the row is active, and lies outside
the buffer otherwise. -/
theorem readDelta_sound (rows : Rows s l g) (small : s.afterH < 100) {masked : Masked}
    {access : Access} (h : s.readDelta masked = some access) :
    match access with
    | .never => records ≤ (masked.value (s.atoms l g)).toNat
    | .row m _ => m < s.preBlock ∧
      (Active s l g m → masked.value (s.atoms l g) = 4 * s.deltaIndex l g m) ∧
      (¬Active s l g m → records ≤ (masked.value (s.atoms l g)).toNat) := by
  unfold readDelta at h
  split at h
  · rename_i never
    split at h
    · rename_i outside
      cases h
      dsimp only
      unfold Masked.value
      rw [never, if_neg (by simp [Guard.holds])]
      exact outside
    · cases h
  · dsimp only at h
    split at h
    · rename_i checks
      cases h
      obtain ⟨inside, guarded, outside, same⟩ := checks
      have active := guards_active rows inside guarded
      refine ⟨inside, fun holds => ?_, fun holds => ?_⟩
      · unfold deltaIndex
        rw [← delta_value _ small, ← same, Affine.value_tidy]
        unfold Masked.value
        rw [if_pos (active.mpr holds)]
      · unfold Masked.value
        rw [if_neg fun yes => holds (active.mp yes)]
        exact outside
    · cases h
  · cases h

/-! ### The same for the call of AITER -/

/-- The shape describes the call, and the kernarg segment holds the call's arguments. -/
structure Describes (s : Shape) (l : Launch) (g : Ids) : Prop where
  batch : g.batch < l.call.batch
  head : g.head < l.call.heads
  varlen : s.varlen = l.call.packed.isSome
  out : word l 6 = BitVec.ofInt 32 l.call.arguments.outStrides.batch ∧
    word l 7 = BitVec.ofInt 32 l.call.arguments.outStrides.head ∧
    word l 8 = BitVec.ofInt 32 l.call.arguments.outStrides.query
  dOut : word l 9 = BitVec.ofInt 32 l.call.arguments.dOutStrides.batch ∧
    word l 10 = BitVec.ofInt 32 l.call.arguments.dOutStrides.head ∧
    word l 11 = BitVec.ofInt 32 l.call.arguments.dOutStrides.query
  delta : given (l := l) s.oneB 12 = BitVec.ofInt 32 l.call.arguments.deltaBatch ∧
    given (l := l) s.oneH s.afterB = BitVec.ofInt 32 l.call.arguments.deltaHead
  longest : s.varlen = false → given (l := l) s.oneLongest s.longest = BitVec.ofInt 32 l.call.longest
  offsets : ∀ packed ∈ l.call.packed,
    (pair (word l s.offsets) (word l (s.offsets + 1))).toNat = packed.2.address

variable (d : Describes s l g)
include d

theorem startWord_offset : s.startWord (l := l) (g := g) = BitVec.ofInt 32 (l.offset g.batch) := by
  unfold startWord Launch.offset
  rw [d.varlen]
  cases packed : l.call.packed with
  | none => rfl
  | some value =>
    rw [if_pos (by rfl)]
    change l.memory.read (s.rows l g + 4 * 0) = _
    unfold rows
    rw [d.offsets value (by rw [packed]; rfl)]
    exact (BitVec.ofInt_toInt).symm

theorem inputIndex_launch (strides : Select.Strides) {first : Nat}
    (held : word l first = BitVec.ofInt 32 strides.batch ∧
      word l (first + 1) = BitVec.ofInt 32 strides.head ∧
      word l (first + 2) = BitVec.ofInt 32 strides.query) (m k : Nat) :
    s.inputIndex l g first m k =
      BitVec.ofInt 32 (l.index strides (rowOf (s := s) (g := g) m) + k) := by
  unfold inputIndex Launch.index rowOf
  rw [startWord_offset d, held.1, held.2.1, held.2.2]
  simp only [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_mul]

theorem deltaIndex_launch (m : Nat) :
    s.deltaIndex l g m = BitVec.ofInt 32 (l.deltaIndex (rowOf (s := s) (g := g) m)) := by
  unfold deltaIndex Launch.deltaIndex rowOf
  rw [startWord_offset d, d.delta.1, d.delta.2]
  simp only [← BitVec.ofInt_natCast, ← BitVec.ofInt_add, ← BitVec.ofInt_mul]
  congr 1
  push_cast
  ring

/-- The mask is that of the source, if the lengths fit 32 bits. -/
theorem active_launch {m : Nat} (numbered : g.x * s.preBlock + m < 2 ^ 31)
    (fits : 0 ≤ l.length g.batch ∧ l.length g.batch < 2 ^ 31) :
    Active s l g m ↔ l.Active (rowOf (s := s) (g := g) m) := by
  have count : s.rowCount l g = BitVec.ofInt 32 (l.length g.batch) := by
    unfold rowCount
    cases packed : l.call.packed with
    | none =>
      have dense : s.varlen = false := by rw [d.varlen, packed]; rfl
      rw [if_neg (by simp [dense]), d.longest dense]
      unfold Launch.length
      rw [packed]
    | some value =>
      rw [if_pos (by rw [d.varlen, packed]; rfl)]
      have start := startWord_offset d
      unfold startWord at start
      rw [if_pos (by rw [d.varlen, packed]; rfl)] at start
      have stop : s.atoms l g qEnd = BitVec.ofInt 32 (l.offset (g.batch + 1)) := by
        unfold Launch.offset
        rw [packed]
        change l.memory.read (s.rows l g + 4 * 1) = _
        unfold rows
        rw [d.offsets value (by rw [packed]; rfl), Nat.add_assoc, ← Nat.mul_add]
        exact (BitVec.ofInt_toInt).symm
      rw [start, stop]
      unfold Launch.length
      rw [packed]
      dsimp only
      rw [Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, ← BitVec.sub_eq_add_neg]
  have exact : (BitVec.ofInt 32 (l.length g.batch)).toInt = l.length g.batch := by
    rw [BitVec.toInt_ofInt]
    exact Int.bmod_eq_of_le (by omega) (by omega)
  unfold Active Launch.Active rowOf
  rw [slt_row numbered, count, exact, decide_eq_true_iff]
  exact ⟨fun h => ⟨d.batch, d.head, h⟩, fun h => h.2.2⟩

omit d

/-! ### Byte addresses -/

/-- The base of an accepted buffer is an argument pointer, of whose second dword 16 bits are kept. -/
theorem pointer_value (wf : G.Wf) (entry : s.AtEntry l g env wave) (small : s.preloaded ≤ 16)
    {low high : Id} {first : Nat} (h : s.pointer G low high = some first) (lane : Fin 64) :
    G.value env low lane = word l first ∧
      G.value env high lane = word l (first + 1) &&& 0xffff := by
  unfold pointer at h
  obtain ⟨index, isLow, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i upper bits found
    obtain ⟨second, isHigh, h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · rename_i checks
      cases h
      refine ⟨(argument_value wf entry small isLow).2 lane, ?_⟩
      rw [Graph.value_of_get env wf found]
      change G.value env upper lane &&& G.value env bits lane = _
      rw [(argument_value wf entry small isHigh).2, checks.1,
        const_value wf (value := 0xffff) (by rw [checks.2]; rfl)]
      rfl
    · cases h
  · cases h

/-- A pointer below `2^48` is its own base. -/
theorem base_value {pointer : BitVec 64} (small : pointer.toNat < 2 ^ 48) {low high : Word}
    (held : pair low high = pointer) : (pair low (high &&& 0xffff)).toNat = pointer.toNat := by
  rw [← held, pair_toNat] at small ⊢
  rw [pair_toNat]
  have bits : (high &&& 0xffff).toNat = high.toNat % 2 ^ 16 := by
    rw [BitVec.toNat_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 16
  have := low.isLt
  rw [bits]
  omega

/-- Below `2^31` bytes the offset of an element does not wrap. -/
theorem element_offset {index : Int} (low : 0 ≤ index) (high : 2 * index < 2 ^ 32) :
    (2 * BitVec.ofInt 32 index).toNat = 2 * index.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofInt]
  change 2 * _ % 2 ^ 32 = _
  omega

theorem entry_offset {index : Int} (low : 0 ≤ index) (high : 4 * index < 2 ^ 32) :
    (4 * BitVec.ofInt 32 index).toNat = 4 * index.toNat := by
  rw [BitVec.toNat_mul, BitVec.toNat_ofInt]
  change 4 * _ % 2 ^ 32 = _
  omega

/-- **Served storages.** Element `k` of an active row of an input whose view lies in a storage of at
most `2^31 - 1` bytes is loaded from its place. -/
theorem input_address (d : Describes s l g) (strides : Select.Strides) {first : Nat}
    (held : word l first = BitVec.ofInt 32 strides.batch ∧
      word l (first + 1) = BitVec.ofInt 32 strides.head ∧
      word l (first + 2) = BitVec.ofInt 32 strides.query) {m k storage : Nat}
    (positive : 0 ≤ l.index strides (rowOf (s := s) (g := g) m))
    (inside : 2 * (l.index strides (rowOf (s := s) (g := g) m) + k) < storage)
    (limit : storage ≤ 2 ^ 31 - 1) :
    (2 * s.inputIndex l g first m k).toNat =
      2 * (l.index strides (rowOf (s := s) (g := g) m)).toNat + 2 * k := by
  rw [inputIndex_launch d strides held, element_offset (by omega) (by omega)]
  omega

theorem delta_address (d : Describes s l g) {m storage : Nat}
    (positive : 0 ≤ l.deltaIndex (rowOf (s := s) (g := g) m))
    (inside : 4 * l.deltaIndex (rowOf (s := s) (g := g) m) < storage)
    (limit : storage ≤ 2 ^ 31 - 1) :
    l.call.delta.address + (4 * s.deltaIndex l g m).toNat =
      l.deltaAddress (rowOf (s := s) (g := g) m) := by
  rw [deltaIndex_launch d, entry_offset positive (by omega)]
  rfl

/-! ### The state at the entry -/

/-- What the descriptor asks the firmware to load, as the shape has it. -/
structure Loads (s : Shape) (abi : Lowering.Abi) : Prop where
  pointer : ∀ L : Lowering.Dispatch, abi.pointerWords L =
    [(BitVec.ofNat 64 L.kernargBase).extractLsb' 0 32, (BitVec.ofNat 64 L.kernargBase).extractLsb' 32 32]
  offset : abi.preloadOffset = 0
  length : abi.preloadLength = s.preloaded
  users : abi.userSgprCount = 2 + s.preloaded
  groups : abi.groupIdX = true ∧ abi.groupIdY = true ∧ abi.groupIdZ = true

/-- Firmware that preloads arguments starts every wave in the state `AtEntry` describes, at the
instruction where the symbolic run starts. -/
theorem atEntry_preloading {abi : Lowering.Abi} (loads : Loads s abi) (preloads : 0 < s.preloaded)
    {grid : Grid} {num_warps : Nat} {start : Machine grid.Group num_warps}
    (starts : Starts abi .preloading l.kernarg start) (global : start.global = l.memory)
    (group : grid.Group) (small : grid.y ≤ 2 ^ 16) (i : Fin num_warps)
    (rows : s.varlen = true → s.rows l ⟨group.1, group.2.1, group.2.2⟩ < 2 ^ 64)
    {env : Env} (regs : env.regs = (start.wave group i).regs) (memory : env.global = start.global) :
    (start.wave group i).pc = 64 ∧ s.AtEntry l ⟨group.1, group.2.1, group.2.2⟩ env i := by
  have launch := starts.wave group i
  have user := launch.user
  have ids := launch.group
  unfold Lowering.Abi.userWords at user
  rw [loads.pointer] at user
  unfold Lowering.Abi.groupWords at ids
  rw [loads.groups.1, loads.groups.2.1, loads.groups.2.2, loads.users] at ids
  refine ⟨?_, ?_⟩
  · have := launch.fresh.1
    unfold Lowering.Abi.firstPc at this
    rw [loads.length, if_neg (by omega)] at this
    exact this
  exact {
    kernarg := by
      have low := user 0 _ rfl
      have high := user 1 _ rfl
      change _ = (BitVec.ofNat 64 l.kernarg.toNat).extractLsb' 0 32 at low
      change _ = (BitVec.ofNat 64 l.kernarg.toNat).extractLsb' 32 32 at high
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq] at low high
      rw [regs, low, high]
      apply BitVec.eq_of_toNat_eq
      rw [pair_toNat, BitVec.extractLsb'_toNat, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow]
      have := l.kernarg.isLt
      omega
    preloaded := fun k inside => by
      have held := user (2 + k) (l.memory.read (l.kernarg.toNat + 4 * k)) (by
        rw [List.getElem?_append_right (by simp)]
        unfold Lowering.Abi.preloadWords
        simp only [List.length_cons, List.length_nil, List.getElem?_map]
        rw [show 2 + k - (0 + 1 + 1) = k by omega, List.getElem?_range (by rw [loads.length]; exact inside)]
        rw [loads.offset, ← global]
        simp only [Option.map_some, Option.some.injEq, Memory.read, dispatch]
        simp [Nat.add_assoc])
      rw [regs, held]
      rfl
    ids := fun axis inside => by
      rw [regs]
      interval_cases axis
      · exact ids 0 _ rfl
      · exact ids 1 _ rfl
      · exact ids 2 _ rfl
    items := fun lane => by
      have inside : Lowering.Dispatch.workItem i lane <
          (dispatch num_warps grid l.kernarg start.global).groupSize.size := by
        change 64 * i.val + lane.val < 64 * num_warps * 1 * 1
        omega
      rw [regs, launch.item lane inside]
      change abi.workItemWord ((64 * i.val + lane.val) % (64 * num_warps))
        ((64 * i.val + lane.val) / (64 * num_warps) % 1)
        ((64 * i.val + lane.val) / (64 * num_warps * 1)) = _
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_one, Nat.mul_one, Nat.div_eq_of_lt (by omega)]
      unfold Lowering.Abi.workItemWord
      simp
    global := memory.trans global
    batch := group.2.1.isLt.trans_le small
    rows := rows }

end AMDGPU.AITER.BwdPreprocess.Addresses.Shape
