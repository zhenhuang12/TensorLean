import AMDGPU.Lowering.Instr.GroupCodes
import AMDGPU.Lowering.Instr.MatrixRows
import AMDGPU.Lowering.Instr.WarpProduct

/-! `wgmma`: a wave loads one element of a factor in every lane, and puts it into the registers of the factor. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {own : Space → Nat → Prop}

theorem low_byte_word (word : Word) : ((NarrowLoad.mk false false .word).value word 0).toNat < 2 ^ 8 ∧
    ∀ byte < 1, wordByte ((NarrowLoad.mk false false .word).value word 0) byte = wordByte word byte := by
  have value : (NarrowLoad.mk false false .word).value word 0 = (word.extractLsb' 0 8).setWidth 32 := rfl
  rw [value]
  refine ⟨by rw [BitVec.toNat_setWidth]; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (BitVec.isLt _), fun byte below => ?_⟩
  apply BitVec.eq_of_getLsbD_eq
  intro bit inside
  simp only [wordByte, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, inside, decide_true, Bool.true_and, Nat.zero_add,
    show 8 * byte + bit < 32 by omega, show 8 * byte + bit < 8 by omega]

/-- A load of one, two or four bytes from LDS into a word. -/
theorem GroupProduct.load_element (p : GroupProduct) (r : Regs) (size : Nat) (sizes : size = 1 ∨ size = 2 ∨ size = 4) :
    ∃ instr op, p.loadCode size = [instr, waitAll] ∧ (∀ next, instr.effect r next = .memory .lgkm op) ∧ op.spills = [] ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion), m.Allows g op result →
        let q := ((m.complete g i op rest result).wave g i).regs
        (∀ lane : Fin 64, r.exec[lane] = true → ((q.vgpr p.raw)[lane]).toNat < 2 ^ (8 * size) ∧
          ∀ byte < size, m.Visible g .vector .lds (((r.vgpr p.place)[lane]).toNat + byte) (wordByte (q.vgpr p.raw)[lane] byte)) ∧
        Keeps rest.regs q [p.raw] [] ∧ ∀ space, (m.complete g i op rest result).memory g space = m.memory g space := by
  let from' : Location := ⟨.lds, some .lgkm, 0, none, Vector.ofFn fun lane => ((r.vgpr p.place)[lane]).toNat + 0⟩
  have located : r.locate (.lds p.place 0) = some from' := rfl
  have place (extra : Nat) (lane : Fin 64) : (from'.address extra)[lane] = some (((r.vgpr p.place)[lane]).toNat + extra) := by
    simp [from', Location.address]
  rcases sizes with rfl | rfl | rfl
  · let form : NarrowLoad := ⟨false, false, .word⟩
    let op : Pending := .nload .lds form p.raw r.exec (from'.address 0) (Vector.replicate 64 0)
    refine ⟨_, op, rfl, fun _ => rfl, rfl, fun m g i rest result allowed => ?_⟩
    have value : ∀ lane : Fin 64, (((m.complete g i op rest result).wave g i).regs.vgpr p.raw)[lane] =
        if r.exec[lane] then form.value (((from'.address 0)[lane].map (result.views 0 lane).read).getD 0) 0
        else (rest.regs.vgpr p.raw)[lane] := fun lane => by
      rw [complete_wave]
      change ((rest.regs.set (.v p.raw r.exec (Vector.ofFn fun lane =>
        form.value (((from'.address 0)[lane].map (result.views 0 lane).read).getD 0) (Vector.replicate 64 (0 : Word))[lane]))).vgpr p.raw)[lane] = _
      simp
    obtain ⟨global, lds⟩ := complete_no_stores m g i op rest (fun _ => rfl) allowed
    refine ⟨fun lane on => ?_, ⟨fun index outside => ?_, fun _ _ => ?_⟩,
      fun space => by cases space <;> simp only [Machine.memory, global, lds]⟩
    · rw [value, ite_eq_left on, place]
      obtain ⟨small, bytes⟩ := low_byte_word ((result.views 0 lane).read ((r.vgpr p.place)[lane]).toNat)
      refine ⟨small, fun byte below => ?_⟩
      change m.Visible g .vector .lds _ (wordByte (form.value ((result.views 0 lane).read ((r.vgpr p.place)[lane]).toNat) 0) byte)
      rw [bytes byte below, Memory.wordByte_read _ _ _ (by omega)]
      exact allowed.views nofun 0 lane _
    · rw [complete_wave]
      change (rest.regs.set (.v p.raw r.exec _)).vgpr index = _
      rw [vgpr_set_v, ite_eq_right (by simpa using outside)]
    · rw [complete_wave]
      rfl
  · obtain ⟨op, effect, lands⟩ := load_half (Group := Group) (waves := waves) r p.place p.raw
    exact ⟨_, op, rfl, effect, Instr.narrowLoad_calm (effect 0), lands⟩
  · obtain ⟨op, effect, lands⟩ := load_words_expected (Group := Group) (waves := waves) r (.lds p.place 0) from' .lgkm 1 p.raw 0 located rfl
    have effect' : ∀ next, (Instr.load 1 p.raw (.lds p.place 0)).effect r next = .memory .lgkm op := fun next => by
      rw [← effect]; rfl
    refine ⟨_, op, rfl, effect', Instr.load_calm effect, fun m g i rest result allowed => ?_⟩
    obtain ⟨visible, keeps⟩ := load_visible (lands m g i rest) allowed
    obtain ⟨-, -, global, lds⟩ := lands m g i rest result allowed
    refine ⟨fun lane on => ⟨BitVec.isLt _, fun byte below => ?_⟩, keeps, fun space => by cases space <;> simp only [Machine.memory, global, lds]⟩
    have seen := visible 0 (by decide) lane on (by rw [place]; rfl) byte below
    rw [place] at seen
    exact seen

/-- Code for each number below `n` in turn. -/
theorem Performs.range (n : Nat) (code : Nat → List Instr) (state : Nat → Machine Group waves → Prop) (start : Machine Group waves)
    (holds : state 0 start) (turn : ∀ k < n, ∀ m, start.Reachable program m → state k m →
      Performs program g i own (code k) m (state (k + 1))) :
    Performs program g i own ((List.range n).flatMap code) start (state n) := by
  induction n with
  | zero =>
    intro pc stop placed rests _
    cases placed
    exact .stay rests holds
  | succ n step =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    exact (step fun k small => turn k (by omega)).append fun m reached holds => turn n (by omega) m reached holds

namespace GroupProduct

variable (p : GroupProduct)

/-! ### Registers that stay -/

/-- The code is done with the first `8 * done` accumulators. `words` are the descriptors, and `scale` is the mask of
`scale-d`. -/
structure Ready (r : Regs) (words : Nat → Word) (scale : Word) (done : Nat) (q : Regs) : Prop where
  keeps : Keeps r q (p.vregs ++ (List.range p.count).map p.dst) p.sregs
  dst : ∀ item < p.count, 8 * done ≤ item → q.vgpr (p.dst item) = r.vgpr (p.dst item)
  full : q.pair execReg = BitVec.allOnes 64
  saved : ∀ lane, q.mask (p.s + 2) lane = r.exec[lane]
  lanes : ∀ lane : Fin 64, (q.vgpr p.v)[lane] = BitVec.ofNat 32 lane.val
  words : ∀ index < 4, ∀ lane : Fin 64, (q.vgpr (p.descriptors + index))[lane] = words index
  copies : ∀ regs, p.placeA = .registers regs → ∀ index < 4, q.vgpr (p.copies + index) = r.vgpr (regs index)
  scale : q.sgpr (p.s + 8) = scale

variable {p}

theorem Ready.exec {r q : Regs} {words : Nat → Word} {scale : Word} {done : Nat} (ready : p.Ready r words scale done q)
    (lane : Fin 64) : q.exec[lane] = true := by
  rw [exec_mask, Regs.mask, ready.full, BitVec.getLsbD_allOnes]
  exact decide_eq_true lane.isLt

/-- The registers that the code for a tile changes. -/
def scratch (p : GroupProduct) (index : Nat) : Prop := p.v < index ∧ index < p.v + 24 ∨ p.v + 28 ≤ index ∧ index < p.v + 40

theorem Ready.step {r q q' : Regs} {words : Nat → Word} {scale : Word} {done : Nat} (ready : p.Ready r words scale done q)
    (apart : p.Apart) {vregs : List Nat} (keeps : Keeps q q' vregs [p.s, p.flag, p.flag + 1])
    (inside : ∀ index ∈ vregs, p.scratch index) : p.Ready r words scale done q' := by
  have free := apart.free
  have away (index : Nat) (out : ¬p.scratch index) : q'.vgpr index = q.vgpr index := keeps.1 _ fun member => out (inside index member)
  have sway (index : Nat) (out : index ≠ p.s ∧ index ≠ p.s + 10 ∧ index ≠ p.s + 11) : q'.sgpr index = q.sgpr index :=
    keeps.2 _ (by simp only [flag, List.mem_cons, List.not_mem_nil, or_false]; omega)
  refine ⟨(ready.keeps.trans (keeps.mono (fun index member => ?_) ?_)), fun item small above => ?_, ?_, fun lane => ?_, fun lane => ?_,
    fun index small lane => ?_, fun regs place index small => ?_, ?_⟩
  · have := inside index member
    refine List.mem_append_left _ (List.mem_map.mpr ⟨index - p.v, List.mem_range.mpr ?_, ?_⟩) <;> simp only [scratch] at this <;> omega
  · intro index member
    simp only [flag, List.mem_cons, List.not_mem_nil, or_false] at member
    exact List.mem_append_left _ (List.mem_map.mpr ⟨index - p.s, List.mem_range.mpr (by omega), by omega⟩)
  · have := apart.dst item small
    rw [away _ (by simp only [scratch]; omega), ready.dst item small above]
  · rw [← ready.full]
    simp only [Regs.pair]
    rw [sway execReg (by omega), sway (execReg + 1) (by omega)]
  · rw [← ready.saved]
    exact mask_eq _ _ _ _ (sway _ (by omega)) (sway _ (by omega))
  · rw [← ready.lanes lane]
    have same := away p.v (by simp only [scratch]; omega)
    simp only [same]
  · rw [← ready.words index small lane]
    have same := away (p.descriptors + index) (by simp only [scratch, descriptors]; omega)
    simp only [same]
  · have small : @LT.lt Nat instLTNat index 4 := small
    rw [← ready.copies regs place index small]
    refine away _ fun member => ?_
    have member : p.v < p.v + 24 + index ∧ p.v + 24 + index < p.v + 24 ∨ p.v + 28 ≤ p.v + 24 + index ∧ p.v + 24 + index < p.v + 40 := member
    omega
  · rw [← ready.scale]
    exact sway _ (by omega)

/-! ### Elements in the registers of a factor -/

variable (p)

/-- The first `n` items of each lane are in the registers of a factor. -/
def Packed (q : Regs) (factor n : Nat) (value : Fin 64 → Nat → Word) : Prop :=
  ∀ lane : Fin 64, ∀ word, 32 * word < n * p.form.itemBits → ∀ bit < 32, ((q.vgpr (factor + word))[lane]).getLsbD bit =
    if 32 * word + bit < n * p.form.itemBits then
      (value lane ((32 * word + bit) / p.form.itemBits)).getLsbD ((32 * word + bit) % p.form.itemBits) else false

theorem item_bits : p.form.itemBits = 8 ∨ p.form.itemBits = 16 ∨ p.form.itemBits = 32 := by
  simp only [MatrixForm.itemBits]
  split <;> simp

/-- What `packCode` writes in a lane. -/
def packed (item : Nat) (value old : Word) : Word :=
  if item * p.form.itemBits % 32 = 0 then value else value <<< (item * p.form.itemBits % 32) ||| old

/-- Where the bits of item `n` are. -/
theorem packed_places {size n bit : Nat} (sizes : size = 8 ∨ size = 16 ∨ size = 32) (inside : bit < 32) :
    let index := 32 * (n * size / 32) + bit
    (n * size % 32 = 0 → (bit < size → index < n * size + size ∧ index / size = n ∧ index % size = bit) ∧
      (size ≤ bit → ¬index < n * size + size)) ∧
    (n * size % 32 ≠ 0 → 32 * (n * size / 32) < n * size ∧
      (bit < n * size % 32 → index < n * size ∧ index < n * size + size ∧ index / size ≠ n) ∧
      (n * size % 32 ≤ bit → ¬index < n * size ∧
        (bit < n * size % 32 + size → index < n * size + size ∧ index / size = n ∧ index % size = bit - n * size % 32) ∧
        (n * size % 32 + size ≤ bit → ¬index < n * size + size))) := by
  rcases sizes with rfl | rfl | rfl <;> refine ⟨fun first => ⟨fun low => ?_, fun high => ?_⟩,
    fun first => ⟨?_, fun early => ?_, fun late => ⟨?_, fun low => ?_, fun high => ?_⟩⟩⟩ <;> omega

/-- The words before item `n` are full. -/
theorem packed_before {size n word bit : Nat} (sizes : size = 8 ∨ size = 16 ∨ size = 32) (inside : bit < 32)
    (below : 32 * word < n * size + size) (other : word ≠ n * size / 32) :
    32 * word < n * size ∧ 32 * word + bit < n * size ∧ 32 * word + bit < n * size + size ∧ (32 * word + bit) / size ≠ n := by
  rcases sizes with rfl | rfl | rfl <;> omega

theorem packed_next {q q' : Regs} {factor n : Nat} {value : Fin 64 → Nat → Word} (before : p.Packed q factor n value) (new : Fin 64 → Word)
    (small : ∀ lane, (new lane).toNat < 2 ^ p.form.itemBits)
    (written : ∀ lane : Fin 64, (q'.vgpr (factor + n * p.form.itemBits / 32))[lane] =
      p.packed n (new lane) (q.vgpr (factor + n * p.form.itemBits / 32))[lane])
    (others : ∀ word, 32 * word < n * p.form.itemBits → word ≠ n * p.form.itemBits / 32 → q'.vgpr (factor + word) = q.vgpr (factor + word)) :
    p.Packed q' factor (n + 1) fun lane item => if item = n then new lane else value lane item := by
  intro lane word below bit inside
  have top (k : Nat) (above : p.form.itemBits ≤ k) : (new lane).getLsbD k = false :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small lane) (Nat.pow_le_pow_right (by decide) above))
  have grown : (n + 1) * p.form.itemBits = n * p.form.itemBits + p.form.itemBits := Nat.succ_mul _ _
  rw [grown] at below ⊢
  beta_reduce
  by_cases here : word = n * p.form.itemBits / 32
  · subst here
    rw [written lane]
    obtain ⟨aligned, shifted⟩ := packed_places (n := n) p.item_bits inside
    unfold packed
    by_cases first : n * p.form.itemBits % 32 = 0
    · rw [ite_eq_left first]
      by_cases low : bit < p.form.itemBits
      · obtain ⟨within, same, rest⟩ := (aligned first).1 low
        rw [ite_eq_left within, same, rest, ite_eq_left rfl]
      · rw [top _ (Nat.le_of_not_lt low), ite_eq_right ((aligned first).2 (Nat.le_of_not_lt low))]
    · obtain ⟨started, early, late⟩ := shifted first
      rw [ite_eq_right first, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, before lane _ started bit inside, decide_eq_true inside]
      by_cases old : bit < n * p.form.itemBits % 32
      · obtain ⟨within, within', other⟩ := early old
        rw [ite_eq_left within, ite_eq_left within', ite_eq_right other, decide_eq_true old]
        simp
      · obtain ⟨beyond, low, high⟩ := late (Nat.le_of_not_lt old)
        rw [ite_eq_right beyond, decide_eq_false old]
        simp only [Bool.not_false, Bool.true_and, Bool.or_false]
        by_cases fits : bit < n * p.form.itemBits % 32 + p.form.itemBits
        · obtain ⟨within, same, rest⟩ := low fits
          rw [ite_eq_left within, same, rest, ite_eq_left rfl]
        · rw [ite_eq_right (high (Nat.le_of_not_lt fits))]
          exact top _ (by omega)
  · obtain ⟨started, within, within', other⟩ := packed_before p.item_bits inside below here
    rw [others word started here, before lane word started bit inside, ite_eq_left within, ite_eq_left within', ite_eq_right other]

end GroupProduct

end AMDGPU.Lowering.Rows
