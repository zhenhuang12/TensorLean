import AMDGPU.Lowering.Instr.WarpWords
import AMDGPU.Lowering.Instr.BitRows
import AMDGPU.Lowering.Instr.PredicateRows

/-! Proofs for the PTX `vote`, `ballot` and `elect` on the warps of a wave. -/

namespace AMDGPU.Lowering.Rows

theorem mem_members (r : Regs) (lane other : Fin 64) :
    other ∈ members r lane ↔ r.exec[other] = true ∧ other.val / 32 = lane.val / 32 := by
  simp [members]

theorem warpLane_mem (r : Regs) (lane : Fin 64) (bit : Fin 32) :
    warpLane lane bit ∈ members r lane ↔ r.exec[warpLane lane bit] = true := by
  rw [mem_members, and_iff_left]
  simp only [warpLane]
  omega

theorem member_bit (r : Regs) (lane other : Fin 64) (member : other ∈ members r lane) :
    warpLane lane ⟨other.val % 32, by omega⟩ = other := by
  have same := ((mem_members r lane other).mp member).2
  apply Fin.ext
  simp only [warpLane]
  omega

/-- The bits that a list of lanes sets. -/
theorem testBit_setBits (holds : Fin 64 → Bool) (lanes : List (Fin 64)) (start i : Nat) :
    (lanes.foldl (fun bits other => if holds other then bits ||| 2 ^ (other.val % 32) else bits) start).testBit i =
      (start.testBit i || lanes.any fun other => holds other && decide (other.val % 32 = i)) := by
  induction lanes generalizing start with
  | nil => simp
  | cons other lanes step =>
    rw [List.foldl_cons, step, List.any_cons]
    cases holds other <;> simp [Nat.testBit_two_pow, Bool.or_assoc]

/-- The ballot of a warp as a number. -/
def ballot (r : Regs) (holds : Fin 64 → Bool) (lane : Fin 64) : Nat :=
  (members r lane).foldl (fun bits other => if holds other then bits ||| 2 ^ (other.val % 32) else bits) 0

theorem ballot_bit (r : Regs) (holds : Fin 64 → Bool) (lane : Fin 64) (bit : Fin 32) :
    (ballot r holds lane).testBit bit = (holds (warpLane lane bit) && r.exec[warpLane lane bit]) := by
  rw [ballot, testBit_setBits, Nat.zero_testBit, Bool.false_or]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨other, member, yes, position⟩
    have same : warpLane lane bit = other := by
      rw [← member_bit r lane other member]
      exact congrArg (warpLane lane) (Fin.ext position.symm)
    have active := ((mem_members r lane other).mp member).1
    subst same
    exact ⟨yes, active⟩
  · rintro ⟨yes, active⟩
    refine ⟨_, (warpLane_mem r lane bit).mpr active, yes, ?_⟩
    simp only [warpLane]
    omega

theorem ballot_word (r : Regs) (holds : Fin 64 → Bool) (lane : Fin 64) (word : Word)
    (bits : ∀ bit : Fin 32, word.getLsbD bit = (holds (warpLane lane bit) && r.exec[warpLane lane bit])) :
    word.toNat = ballot r holds lane := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < 32
  · exact (bits ⟨i, inside⟩).trans (ballot_bit r holds lane ⟨i, inside⟩).symm
  · change word.getLsbD i = _
    rw [BitVec.getLsbD_of_ge _ _ (by omega), ballot, testBit_setBits, Nat.zero_testBit, Bool.false_or]
    symm
    apply List.any_eq_false.mpr
    intro other _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    omega

theorem mem_vregs (t : Scratch) (index : Nat) : index ∈ t.vregs ↔ t.v ≤ index ∧ index < t.v + 40 := by
  simp only [Scratch.vregs, List.mem_map, List.mem_range]
  exact ⟨by rintro ⟨offset, small, rfl⟩; omega, fun bounds => ⟨index - t.v, by omega, by omega⟩⟩

theorem mem_sregs (t : Scratch) (index : Nat) : index ∈ t.sregs ↔ t.s ≤ index ∧ index < t.s + 16 := by
  simp only [Scratch.sregs, List.mem_map, List.mem_range]
  exact ⟨by rintro ⟨offset, small, rfl⟩; omega, fun bounds => ⟨index - t.s, by omega, by omega⟩⟩

theorem prelude_regs (t : Scratch) : [t.v, t.v + 1, t.v + 2, t.v + 3, t.v + 4] ⊆ t.vregs ∧
    [t.s, t.s + 1, t.s + 2, t.s + 3] ⊆ t.sregs := by
  constructor <;> intro index member <;>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member <;>
    simp only [mem_vregs, mem_sregs] <;> omega

theorem ballot_row_expected : BallotRowExpected := by
  intro t dst p r avoids free
  obtain ⟨r₁, run₁, words, keeps₁⟩ := warp_words t p r free
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .vop1 .mov dst (.vgpr (t.v + 1)))
    (value := fun lane => (r₁.vgpr (t.v + 1))[lane]) fun _ => rfl
  have same : r₁.exec = r.exec := keeps₁.sameExec
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  have value : ∀ lane : Fin 64, r.exec[lane] = true →
      (r₁.vgpr (t.v + 1))[lane] = BitVec.ofNat 32 (ballot r (r.mask p ·) lane) := by
    intro lane active
    rw [← ballot_word r (r.mask p ·) lane _ (words lane active).2.1, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  refine ⟨r₂, fun lane => BitVec.ofNat 32 (ballot r (r.mask p ·) lane), run₁.append run₂, ?_, ?_, ?_⟩
  · intro lane
    rw [writes₂ lane, same]
    cases active : r.exec[lane] with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have outside := avoids.1 dst rfl
      rw [keeps₁.1 dst (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
    | true => simp only [ite_true, value lane active]
  · intro lane
    rw [BitVec.toNat_ofNat]
    apply Nat.mod_eq_of_lt
    apply Nat.lt_pow_two_of_testBit
    intro i large
    rw [ballot, testBit_setBits, Nat.zero_testBit, Bool.false_or]
    apply List.any_eq_false.mpr
    intro other _
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]
    omega
  · refine (keeps₁.append keeps₂).mono ?_ ?_
    · intro index member
      rcases List.mem_append.mp member with before | after
      · exact List.mem_cons_of_mem _ ((prelude_regs t).1 before)
      · rw [List.mem_singleton.mp after]
        exact List.mem_cons_self
    · intro index member
      exact (prelude_regs t).2 (by simpa using member)

theorem mem_lane (r : Regs) (lane : Fin 64) (active : r.exec[lane] = true) : lane ∈ members r lane :=
  (mem_members r lane lane).mpr ⟨active, rfl⟩

/-- Two ballots are equal when the predicates agree on all members. -/
theorem ballot_eq (r : Regs) (first second : Fin 64 → Bool) (lane : Fin 64) :
    ballot r first lane = ballot r second lane ↔ ∀ other ∈ members r lane, first other = second other := by
  constructor
  · intro same other member
    have bit := congrArg (·.testBit (other.val % 32)) same
    have here := member_bit r lane other member
    have active := ((mem_members r lane other).mp member).1
    have value : ∀ holds : Fin 64 → Bool, (ballot r holds lane).testBit (other.val % 32) = holds other := by
      intro holds
      have found := ballot_bit r holds lane ⟨other.val % 32, by omega⟩
      simpa only [here, active, Bool.and_true] using found
    exact (value first).symm.trans (bit.trans (value second))
  · intro agree
    apply Nat.eq_of_testBit_eq
    intro i
    have same : ((members r lane).any fun other => first other && decide (other.val % 32 = i)) =
        (members r lane).any fun other => second other && decide (other.val % 32 = i) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true]
      exact ⟨fun ⟨other, member, yes⟩ => ⟨other, member, by rw [← agree other member]; exact yes⟩,
        fun ⟨other, member, yes⟩ => ⟨other, member, by rw [agree other member]; exact yes⟩⟩
    rw [ballot, ballot, testBit_setBits, testBit_setBits, same]

theorem ballot_none (r : Regs) (lane : Fin 64) : ballot r (fun _ => false) lane = 0 := by
  rw [ballot]
  generalize members r lane = lanes
  induction lanes with
  | nil => rfl
  | cons _ _ step => exact step

/-- What `Vote.code` computes from the two ballots. -/
def Vote.value : Vote → Nat → Nat → Bool
  | .all, ballot, active => decide (ballot = active)
  | .any, ballot, _ => decide (ballot ≠ 0)
  | .uni, ballot, active => decide (ballot = active) || decide (ballot = 0)

theorem vote_code (vote : Vote) : Implements vote.code [.w32, .w32] 0 [] fun operands _ =>
    match operands with
    | [ballot, active] => bit (vote.value ballot active)
    | _ => none := by
  refine implements_bit (by cases vote <;> decide) (by cases vote <;> rfl) (by cases vote <;> decide)
    fun sources bits count flags => ?_
  match sources, count with
  | [a, b], _ =>
    refine ⟨_, rfl, ?_⟩
    have zero : (0 : Word).toNat = 0 := rfl
    have unequal : (VCmp.u32 .ne).eval a 0 = decide (a.toNat ≠ 0) :=
      (Ops.compare_expected a 0).2.2.2.2.2.2.2.2.2.2.1
    cases vote <;> simp only [Vote.code] <;> evaluate <;>
      simp only [equal_limit, unequal, zero] <;> rfl

theorem vote_value (vote : Vote) (r : Regs) (holds : Fin 64 → Bool) (lane : Fin 64)
    (active : r.exec[lane] = true) :
    vote.value (ballot r holds lane) (ballot r (fun _ => true) lane) =
      vote.result ((members r lane).map holds) := by
  have none : ballot r holds lane = 0 ↔ ∀ other ∈ members r lane, holds other = false := by
    rw [← ballot_none r lane]
    exact ballot_eq r holds _ lane
  have all := ballot_eq r holds (fun _ => true) lane
  apply Bool.eq_iff_iff.mpr
  cases vote with
  | all => simp [Vote.value, Vote.result, all]
  | any => simp [Vote.value, Vote.result, none]
  | uni =>
    obtain ⟨first, rest, list⟩ : ∃ first rest, members r lane = first :: rest := by
      cases found : members r lane with
      | nil => have := mem_lane r lane active; rw [found] at this; cases this
      | cons first rest => exact ⟨first, rest, rfl⟩
    simp only [Vote.value, Vote.result, Bool.or_eq_true, decide_eq_true_eq, all, none, list, List.map_cons, List.headD_cons,
      List.all_eq_true, beq_iff_eq, List.mem_cons, List.mem_map]
    constructor
    · rintro (yes | no) value (rfl | ⟨other, member, rfl⟩)
      · rfl
      · rw [yes other (.inr member), yes first (.inl rfl)]
      · rfl
      · rw [no other (.inr member), no first (.inl rfl)]
    · intro agree
      cases head : holds first with
      | true =>
        left
        rintro other (rfl | member)
        · exact head
        · rw [agree _ (.inr ⟨other, member, rfl⟩), head]
      | false =>
        right
        rintro other (rfl | member)
        · exact head
        · rw [agree _ (.inr ⟨other, member, rfl⟩), head]

/-- The registers of a code after the prelude are temporaries, except for its results. -/
theorem place_regs (t : Scratch) (sources : List VSrc) (dst : Nat) (masks : List Nat) (code : Code)
    (words : code.temps ≤ 30) (bits : 2 * code.maskTemps + 2 ≤ 10) :
    (∀ index ∈ (t.place sources dst masks).vregs code,
      index ∈ (List.range code.words.length).map (dst + ·) ∨ index ∈ t.vregs) ∧
    ∀ index ∈ (t.place sources dst masks).sregs code,
      index ∈ masks.flatMap (fun low => [low, low + 1]) ∨ index ∈ t.sregs := by
  constructor <;> intro index member <;>
    simp only [Placement.vregs, Placement.sregs, List.mem_append] at member
  · refine member.imp_right fun temporary => ?_
    simp only [Scratch.place, List.mem_map, List.mem_range] at temporary
    obtain ⟨offset, small, rfl⟩ := temporary
    rw [mem_vregs]
    omega
  · refine member.imp_right fun temporary => ?_
    simp only [Scratch.place, List.mem_map, List.mem_range] at temporary
    obtain ⟨offset, small, rfl⟩ := temporary
    rw [mem_sregs]
    omega

theorem vote_row_expected : VoteRowExpected := by
  intro vote t dst p r apart low free
  obtain ⟨r₁, run₁, words, keeps₁⟩ := warp_words t p r free
  have same : r₁.exec = r.exec := keeps₁.sameExec
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  let place := t.place [.vgpr (t.v + 1), .vgpr (t.v + 2)] (t.v + 5) [dst]
  have small : vote.code.maskTemps ≤ 3 ∧ vote.code.temps = 0 := by cases vote <;> decide
  have fits : place.Fits vote.code := by
    unfold Scratch.Apart at apart
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro index member
      simp only [place, Scratch.place, List.mem_cons, List.not_mem_nil, or_false, VSrc.vgpr.injEq] at member ⊢
      omega
    · intro index member
      simp [place, Scratch.place] at member
    · intro index member
      simp [place, Scratch.place] at member
    · left
      have none : vote.code.words = [] := by cases vote <;> rfl
      simp only [place, Scratch.place, none, List.length_nil]
      omega
    · intro index member
      simp only [place, Scratch.place, List.mem_singleton] at member ⊢
      omega
    · exact List.pairwise_singleton _ _
    · simp only [place, Scratch.place]
      omega
  obtain ⟨size, _, correct⟩ := vote_code vote
  obtain ⟨r₂, values, flags, run₂, results, _, masks, keeps₂⟩ :=
    correct place r₁ fits rfl rfl (by cases vote <;> rfl)
  refine ⟨r₂, run₁.append run₂, fun lane => ?_, ?_⟩
  · rw [masks 0 dst rfl lane, same]
    cases active : r.exec[lane] with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      unfold Scratch.Apart at apart
      refine keeps₁.sameMask dst ?_ ?_ lane <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega
    | true =>
      simp only [ite_true]
      obtain ⟨_, first, second⟩ := words lane active
      have value := (results lane _ rfl).2
      rw [value]
      have one := ballot_word r (r.mask p ·) lane _ first
      have two := ballot_word r (fun _ => true) lane _ fun bit => (second bit).trans (Bool.true_and _).symm
      change vote.value ((r₁.vgpr (t.v + 1))[lane]).toNat ((r₁.vgpr (t.v + 2))[lane]).toNat = _
      rw [one, two]
      exact vote_value vote r (r.mask p ·) lane active
  · have regs := place_regs t [.vgpr (t.v + 1), .vgpr (t.v + 2)] (t.v + 5) [dst] vote.code (by omega) (by omega)
    have none : vote.code.words = [] := by cases vote <;> rfl
    refine (keeps₁.append keeps₂).mono ?_ ?_
    · intro index member
      rcases List.mem_append.mp member with before | after
      · exact (prelude_regs t).1 before
      · rcases regs.1 index after with result | temporary
        · simp [none] at result
        · exact temporary
    · intro index member
      rcases List.mem_append.mp member with before | after
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((prelude_regs t).2 before))
      · rcases regs.2 index after with result | temporary
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
            or_false] at result
          rcases result with rfl | rfl <;> simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ temporary)

/-! ### `elect` -/

/-- The lowest one bit. -/
def firstBit (a : Word) : Nat := (Ops.ffbhU32 a.reverse).toNat

theorem firstBit_spec (a : Word) (bit : Fin 32) (set : a.getLsbD bit = true) :
    firstBit a < 32 ∧ a.getLsbD (firstBit a) = true := by
  have reversed : ∀ i < 32, a.reverse.getLsbD i = a.getLsbD (31 - i) := fun i bound =>
    getLsbD_reverse_word a i bound
  have nonzero : a.reverse ≠ 0 := by
    intro zero
    have flipped := reversed (31 - bit) (by omega)
    rw [zero, show 31 - (31 - bit.val) = bit by omega, set] at flipped
    simp at flipped
  have positive : a.reverse.toNat ≠ 0 := fun zero => nonzero ((toNat_zero _).mpr zero)
  have value : firstBit a = 31 - a.reverse.toNat.log2 := by
    rw [firstBit, (Ops.leading_zeros_expected a.reverse).2, ite_eq_right nonzero]
  have bound := log2_word a.reverse
  refine ⟨by omega, ?_⟩
  rw [value, ← reversed _ bound]
  exact Nat.testBit_log2 positive

theorem elect_code : Implements electCode [.w32, .w32] 0 [.w32] fun operands _ =>
    match operands with
    | [lane, active] => some ([firstBit (BitVec.ofNat 32 active)],
        [decide (lane % 32 = firstBit (BitVec.ofNat 32 active))])
    | _ => none := by
  refine implements (by decide) rfl (by decide) ?_
  intro sources bits count flags expected found
  match sources, count with
  | [lane, active], _ =>
    cases found
    have low : (VOp2.and.eval 31 lane).toNat = lane.toNat % 32 := by
      change (31 &&& lane).toNat = _
      rw [BitVec.toNat_and, Nat.and_comm]
      exact Nat.and_two_pow_sub_one_eq_mod lane.toNat 5
    have value : electCode.eval [lane, active] bits = ([Ops.ffbhU32 active.reverse],
        [(VCmp.u32 .eq).eval (Ops.ffbhU32 active.reverse) (VOp2.and.eval 31 lane)]) := by
      simp only [electCode]
      evaluate
      rfl
    have again : BitVec.ofNat 32 (RegWidth.w32.value (List.drop RegWidth.w32.regs [lane, active])) = active := by
      change BitVec.ofNat 32 active.toNat = active
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    simp only [value, again, equal_limit, low]
    refine ⟨rfl, ?_⟩
    simp only [List.cons.injEq, and_true]
    exact decide_eq_decide.mpr eq_comm

/-- The lanes of a warp hold the same word of a lane mask. -/
theorem warp_word_same (value : Fin 64 → Word) (bits : Fin 64 → Bool) (first second : Fin 64)
    (near : first.val / 32 = second.val / 32) (one : IsWarpWord value bits first)
    (two : IsWarpWord value bits second) : value first = value second := by
  apply BitVec.eq_of_getLsbD_eq
  intro i bound
  have lanes : warpLane first ⟨i, bound⟩ = warpLane second ⟨i, bound⟩ := by
    apply Fin.ext
    simp only [warpLane, near]
  have here := one ⟨i, bound⟩
  rw [lanes] at here
  exact here.trans (two ⟨i, bound⟩).symm

theorem elect_fits (t : Scratch) (dst p : Nat) (outside : dst < t.v ∨ t.v + 40 ≤ dst)
    (apart : p + 1 < t.s ∨ t.s + 16 ≤ p) (low : p + 1 < execReg) (free : t.s + 16 ≤ execReg) :
    (t.place [.vgpr t.v, .vgpr (t.v + 2)] dst [p]).Fits electCode := by
  have temps : electCode.temps = 3 := rfl
  have maskTemps : electCode.maskTemps = 1 := rfl
  have size : electCode.words.length = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro index member
    left
    change index < t.v + 10
    simp only [Scratch.place, List.mem_cons, List.not_mem_nil, or_false, VSrc.vgpr.injEq] at member
    rcases member with same | same <;> rw [same] <;> omega
  · intro index member
    simp [Scratch.place] at member
  · intro index member
    simp [Scratch.place] at member
  · simp only [Scratch.place]
    omega
  · intro index member
    simp only [Scratch.place, List.mem_singleton] at member ⊢
    omega
  · exact List.pairwise_singleton _ _
  · simp only [Scratch.place]
    omega

/-- The first active lane of a warp is active. -/
theorem elect_active (r : Regs) (word : Fin 64 → Word) (lane : Fin 64) (on : r.exec[lane] = true)
    (bits : IsWarpWord word (fun lane => r.exec[lane]) lane) :
    ∃ bound : firstBit (word lane) < 32, r.exec[warpLane lane ⟨firstBit (word lane), bound⟩] = true := by
  have here := member_bit r lane lane (mem_lane r lane on)
  have set : (word lane).getLsbD (⟨lane.val % 32, by omega⟩ : Fin 32) = true := by
    refine (bits _).trans ?_
    simp only [here, on]
  obtain ⟨bound, found⟩ := firstBit_spec _ _ set
  exact ⟨bound, (bits ⟨_, bound⟩).symm.trans found⟩

theorem elect_row_expected : ElectRowExpected := by
  intro t dst p r avoids apart low free
  have outside := avoids.1 dst rfl
  unfold Scratch.Apart at apart
  obtain ⟨r₁, run₁, words, keeps₁⟩ := warp_words t execReg r free
  have same : r₁.exec = r.exec := keeps₁.sameExec
    (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)
  let place := t.place [.vgpr t.v, .vgpr (t.v + 2)] dst [p]
  have size : electCode.words.length = 1 := rfl
  have temps : electCode.temps = 3 := rfl
  have maskTemps : electCode.maskTemps = 1 := rfl
  have fits : place.Fits electCode := elect_fits t dst p outside apart low free
  obtain ⟨_, _, correct⟩ := elect_code
  obtain ⟨r₂, values, flags, run₂, results, writes, masks, keeps₂⟩ := correct place r₁ fits rfl rfl rfl
  have written : Writes r₁ r₂ dst fun lane => (values lane).getD 0 0 := writes 0 (by rw [size]; omega)
  clear writes
  obtain ⟨word, isWord⟩ : ∃ word : Fin 64 → Word, ∀ lane, word lane = (r₁.vgpr (t.v + 2))[lane] :=
    ⟨_, fun _ => rfl⟩
  have wordBits : ∀ lane : Fin 64, r.exec[lane] = true →
      IsWarpWord word (fun lane => r.exec[lane]) lane := fun lane on bit =>
    (congrArg (·.getLsbD bit) (isWord lane)).trans ((words lane on).2.2 bit)
  let leader (lane : Fin 64) : Nat := firstBit (word lane)
  have result : ∀ lane : Fin 64, r.exec[lane] = true →
      ((values lane).getD 0 0).toNat = leader lane ∧
        (flags lane).getD 0 false = decide (lane.val % 32 = leader lane) := by
    intro lane on
    have both := results lane _ rfl
    have number : (r₁.vgpr t.v)[lane] = BitVec.ofNat 32 lane := (words lane on).1
    have back : BitVec.ofNat 32 ((r₁.vgpr (t.v + 2))[lane]).toNat = (r₁.vgpr (t.v + 2))[lane] := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have first : [((values lane).getD 0 0).toNat] =
        [firstBit (BitVec.ofNat 32 ((r₁.vgpr (t.v + 2))[lane]).toNat)] := both.1
    have second : flags lane = [decide (((r₁.vgpr t.v)[lane]).toNat % 32 =
        firstBit (BitVec.ofNat 32 ((r₁.vgpr (t.v + 2))[lane]).toNat))] := both.2
    rw [back, ← isWord] at first second
    refine ⟨List.head_eq_of_cons_eq first, ?_⟩
    rw [second, number, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : lane.val < 2 ^ 32)]
    rfl
  refine ⟨r₂, leader, run₁.append run₂, fun lane on => ⟨?_, ?_⟩, fun lane on => ?_, fun lane off => ?_,
    fun lane => ?_, ?_⟩
  · obtain ⟨bound, on'⟩ := elect_active r word lane on (wordBits lane on)
    refine ⟨_, (warpLane_mem r lane _).mpr on', ?_⟩
    change (lane.val / 32 * 32 + firstBit (word lane)) % 32 = firstBit (word lane)
    omega
  · intro other member
    obtain ⟨on', near⟩ := (mem_members r lane other).mp member
    have equal := warp_word_same word _ other lane near (wordBits other on') (wordBits lane on)
    exact congrArg firstBit equal
  · rw [written.active lane (by rw [same]; exact on)]
    exact (result lane on).1
  · rw [written lane, same, off]
    simp only [Bool.false_eq_true, ite_false]
    rw [keeps₁.1 dst (by simp only [List.mem_cons, List.not_mem_nil, or_false]; omega)]
  · rw [masks 0 p rfl lane, same]
    cases on : r.exec[lane] with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      refine keeps₁.sameMask p ?_ ?_ lane <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] <;> omega
    | true =>
      simp only [ite_true]
      exact (result lane on).2
  · have regs := place_regs t [.vgpr t.v, .vgpr (t.v + 2)] dst [p] electCode (by omega) (by omega)
    refine (keeps₁.append keeps₂).mono ?_ ?_
    · intro index member
      rcases List.mem_append.mp member with before | after
      · exact List.mem_cons_of_mem _ ((prelude_regs t).1 before)
      · rcases regs.1 index after with result | temporary
        · simp only [size, List.range_one, List.map_cons, List.map_nil, List.mem_singleton, Nat.add_zero] at result
          rw [result]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ temporary
    · intro index member
      rcases List.mem_append.mp member with before | after
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ((prelude_regs t).2 before))
      · rcases regs.2 index after with result | temporary
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
            or_false] at result
          rcases result with rfl | rfl <;> simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ temporary)

end AMDGPU.Lowering.Rows
