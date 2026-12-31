import AMDGPU.Lowering.Instr.ScanRows

/-! The PTX `shfl` on the warps of a wave. -/

namespace AMDGPU.Lowering.Rows

theorem low_bits (a : Word) : (VOp2.and.eval 31 a).toNat = a.toNat % 32 := by
  change (31 &&& a).toNat = _
  rw [BitVec.toNat_and, Nat.and_comm]
  exact Nat.and_two_pow_sub_one_eq_mod a.toNat 5

theorem shift_eight (a : Word) : (VOp2.lshrrev.eval 8 a).toNat = a.toNat / 256 := by
  change (a >>> 8).toNat = _
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem warp_base : ∀ lane < 64, 32 &&& lane = lane / 32 * 32 := by decide

/-- The largest lane of a segment, a value of the PTX pseudocode. -/
def shuffleMost (lane c : Nat) : Nat :=
  (lane &&& (c / 256 % 32)) ||| (c % 32 &&& (31 ^^^ (c / 256 % 32)))

theorem shuffleMost_small (lane c : Nat) : shuffleMost lane c < 32 :=
  Nat.or_lt_two_pow (n := 5) (Nat.and_lt_two_pow _ (by omega))
    (Nat.and_lt_two_pow _ (Nat.xor_lt_two_pow (by omega) (by omega)))

/-- The candidate lane and the predicate without integers below zero. -/
def Shuffle.choice (mode : Shuffle) (lane b c : Nat) : Nat × Bool :=
  let segment := c / 256 % 32
  let most := shuffleMost lane c
  let least := (lane &&& segment) ||| (b % 32 &&& (31 ^^^ segment))
  let (j, holds) := match mode with
    | .up => (lane - b % 32, decide (most + b % 32 ≤ lane))
    | .down => (lane + b % 32, decide (lane + b % 32 ≤ most))
    | .bfly => (lane ^^^ (b % 32), decide (lane ^^^ (b % 32) ≤ most))
    | .idx => (least, decide (least ≤ most))
  (if holds then j else lane, holds)

theorem shuffle_choice (mode : Shuffle) (lane b c : Nat) : mode.source lane b c = mode.choice lane b c := by
  cases mode with
  | up =>
    have same : decide ((lane : Int) - (b % 32 : Nat) ≥ (shuffleMost lane c : Nat)) =
        decide (shuffleMost lane c + b % 32 ≤ lane) := decide_eq_decide.mpr (by omega)
    have back : ((lane : Int) - (b % 32 : Nat)).toNat = lane - b % 32 := by omega
    change ((if decide ((lane : Int) - (b % 32 : Nat) ≥ (shuffleMost lane c : Nat)) = true then
      ((lane : Int) - (b % 32 : Nat)).toNat else lane), decide ((lane : Int) - (b % 32 : Nat) ≥ (shuffleMost lane c : Nat))) = _
    rw [same, back]
    rfl
  | down =>
    have back : ((lane : Int) + (b % 32 : Nat)).toNat = lane + b % 32 := by omega
    change ((if decide (lane + b % 32 ≤ shuffleMost lane c) = true then
      ((lane : Int) + (b % 32 : Nat)).toNat else lane), decide (lane + b % 32 ≤ shuffleMost lane c)) = _
    rw [back]
    rfl
  | bfly => rfl
  | idx => rfl

theorem choice_small (mode : Shuffle) (lane b c : Nat) (small : lane < 32) :
    (mode.choice lane b c).1 < 32 := by
  have most := shuffleMost_small lane c
  cases mode <;> simp only [Shuffle.choice, decide_eq_true_eq] <;> split_ifs <;> omega

theorem shuffle_code (mode : Shuffle) : Implements mode.code [.w32, .w32, .w32] 0 [.w32] fun operands _ =>
    match operands with
    | [lane, b, c] => if lane < 64 then
        some ([lane / 32 * 32 + (mode.choice (lane % 32) b c).1], [(mode.choice (lane % 32) b c).2])
      else none
    | _ => none := by
  refine implements (by cases mode <;> decide) (by cases mode <;> rfl) (by cases mode <;> decide) ?_
  intro sources bits count flags expected found
  match sources, count with
  | [lane, b, c], _ =>
    change (if lane.toNat < 64 then some ([lane.toNat / 32 * 32 + (mode.choice (lane.toNat % 32) b.toNat c.toNat).1],
      [(mode.choice (lane.toNat % 32) b.toNat c.toNat).2]) else none) = some expected at found
    split_ifs at found with inside
    cases found
    have own := low_bits lane
    have amount := low_bits b
    have limit := low_bits c
    have segment : (VOp2.and.eval 31 (VOp2.lshrrev.eval 8 c)).toNat = c.toNat / 256 % 32 := by
      rw [low_bits, shift_eight]
    have base : (VOp2.and.eval 32 lane).toNat = lane.toNat / 32 * 32 :=
      (BitVec.toNat_and 32 lane).trans (warp_base _ inside)
    have ands : ∀ x y : Word, (VOp2.and.eval x y).toNat = x.toNat &&& y.toNat := BitVec.toNat_and
    have ors : ∀ x y : Word, (VOp2.or.eval x y).toNat = x.toNat ||| y.toNat := BitVec.toNat_or
    have xors : ∀ x y : Word, (VOp2.xor.eval x y).toNat = x.toNat ^^^ y.toNat := BitVec.toNat_xor
    have thirtyOne : (31 : Word).toNat = 31 := rfl
    have sums : ∀ x y : Word, (VOp2.addU32.eval x y).toNat = (x.toNat + y.toNat) % 2 ^ 32 := BitVec.toNat_add
    have most : (VOp2.or.eval (VOp2.and.eval (VOp2.and.eval 31 lane) (VOp2.and.eval 31 (VOp2.lshrrev.eval 8 c)))
        (VOp2.and.eval (VOp2.and.eval 31 c) (VOp2.xor.eval 31 (VOp2.and.eval 31 (VOp2.lshrrev.eval 8 c))))).toNat =
        shuffleMost (lane.toNat % 32) c.toNat := by
      rw [ors, ands (VOp2.and.eval 31 lane), ands (VOp2.and.eval 31 c), xors, own, limit, segment, thirtyOne]
      rfl
    have mostSmall := shuffleMost_small (lane.toNat % 32) c.toNat
    have small := choice_small mode (lane.toNat % 32) b.toNat c.toNat (by omega)
    have finish : ∀ (picked : Word) (holds : Bool), picked.toNat = (mode.choice (lane.toNat % 32) b.toNat c.toNat).1 →
        holds = (mode.choice (lane.toNat % 32) b.toNat c.toNat).2 →
        values [.w32] [VOp2.addU32.eval (VOp2.and.eval 32 lane) picked] =
          [lane.toNat / 32 * 32 + (mode.choice (lane.toNat % 32) b.toNat c.toNat).1] ∧
        [holds] = [(mode.choice (lane.toNat % 32) b.toNat c.toNat).2] := by
      intro picked holds first second
      refine ⟨?_, by rw [second]⟩
      change [(VOp2.addU32.eval _ picked).toNat] = _
      rw [sums, base, first, Nat.mod_eq_of_lt (by omega)]
    have below : ∀ x y : Word, (VCmp.u32 .le).eval x y = decide (x.toNat ≤ y.toNat) := fun x y => rfl
    have moved : ∀ x : Word, VOp1.mov.eval x = x := fun _ => rfl
    cases mode with
    | up =>
      simp only [Shuffle.code, List.cons_append, List.nil_append]
      evaluate
      refine finish _ _ ?_ ?_
      · simp only [Shuffle.choice, below, sums, most, own, amount, Nat.mod_eq_of_lt (show
          shuffleMost (lane.toNat % 32) c.toNat + b.toNat % 32 < 2 ^ 32 by omega), decide_eq_true_eq]
        split_ifs with holds
        · have difference := BitVec.toNat_sub (VOp2.and.eval 31 lane) (VOp2.and.eval 31 b)
          refine Eq.trans difference ?_
          rw [own, amount]
          omega
        · exact own
      · simp only [Shuffle.choice, below, sums, most, own, amount, Nat.mod_eq_of_lt (show
          shuffleMost (lane.toNat % 32) c.toNat + b.toNat % 32 < 2 ^ 32 by omega)]
    | down =>
      simp only [Shuffle.code, List.cons_append, List.nil_append]
      evaluate
      have sum : (VOp2.addU32.eval (VOp2.and.eval 31 lane) (VOp2.and.eval 31 b)).toNat =
          lane.toNat % 32 + b.toNat % 32 := by
        rw [sums, own, amount, Nat.mod_eq_of_lt (by omega)]
      refine finish _ _ ?_ ?_
      · simp only [Shuffle.choice, below, most, sum, decide_eq_true_eq]
        split_ifs
        · exact sum
        · exact own
      · simp only [Shuffle.choice, below, most, sum]
    | bfly =>
      simp only [Shuffle.code, List.cons_append, List.nil_append]
      evaluate
      have other : (VOp2.xor.eval (VOp2.and.eval 31 lane) (VOp2.and.eval 31 b)).toNat =
          lane.toNat % 32 ^^^ b.toNat % 32 := by
        rw [xors, own, amount]
      refine finish _ _ ?_ ?_
      · simp only [Shuffle.choice, below, most, other, decide_eq_true_eq]
        split_ifs
        · exact other
        · exact own
      · simp only [Shuffle.choice, below, most, other]
    | idx =>
      simp only [Shuffle.code, List.cons_append, List.nil_append]
      evaluate
      have other : (VOp2.or.eval (VOp2.and.eval (VOp2.and.eval 31 lane) (VOp2.and.eval 31 (VOp2.lshrrev.eval 8 c)))
          (VOp2.and.eval (VOp2.and.eval 31 b) (VOp2.xor.eval 31 (VOp2.and.eval 31 (VOp2.lshrrev.eval 8 c))))).toNat =
          (lane.toNat % 32 &&& (c.toNat / 256 % 32)) ||| (b.toNat % 32 &&& (31 ^^^ (c.toNat / 256 % 32))) := by
        rw [ors, ands (VOp2.and.eval 31 lane), ands (VOp2.and.eval 31 b), xors, own, amount, segment, thirtyOne]
      refine finish _ _ ?_ ?_
      · simp only [Shuffle.choice, below, most, other, decide_eq_true_eq]
        split_ifs
        · exact other
        · exact own
      · simp only [Shuffle.choice, below, most, other]

theorem single_lane : ∀ other : Fin 64, (List.finRange 64).filter (fun lane => decide (lane = other)) = [other] := by
  decide

/-- A scan for the number of one active lane finds the value of that lane. -/
theorem scan_single (active : Fin 64 → Bool) (value : Fin 64 → Word) (other : Fin 64) (on : active other = true) :
    (List.finRange 64).foldl (scanValue (.integer .or) (·.val) (fun lane => if active lane then value lane else 0) other.val) 0 =
      value other := by
  rw [scan_filter (.integer .or) (0 : Word) (fun _ => BitVec.zero_or) _ active value]
  have only : (List.finRange 64).filter (fun lane => active lane && decide (lane.val = other.val)) = [other] := by
    rw [← single_lane other]
    refine List.filter_congr fun lane _ => ?_
    by_cases same : lane = other
    · rw [same, on]
      simp
    · have apart : lane.val ≠ other.val := fun value => same (Fin.ext value)
      simp only [same, apart, decide_false, Bool.and_false]
  rw [only]
  exact BitVec.or_zero

theorem scan_register (r : Regs) (a : VSrc) (other : Fin 64) (on : r.exec[other] = true) (number : Nat)
    (here : number = other.val) :
    (List.finRange 64).foldl (scanValue (.integer .or) (·.val) (fun lane => if r.exec[lane] then r.vsrc lane a else 0) number) 0 =
      r.vsrc other a := by
  rw [here]
  exact scan_single (fun lane => r.exec[lane]) (fun lane => r.vsrc lane a) other on

theorem shuffle_fits (mode : Shuffle) (t : Scratch) (p : Nat) (b c : VSrc) (bAvoids : t.Avoids b)
    (cAvoids : t.Avoids c) (apart : t.Apart p) (low : p + 1 < execReg) (free : t.s + 16 ≤ execReg) :
    (t.place [.vgpr t.v, b, c] (t.v + 6) [p]).Fits mode.code := by
  have temps : mode.code.temps = 14 := by cases mode <;> rfl
  have maskTemps : mode.code.maskTemps = 1 := by cases mode <;> rfl
  have size : mode.code.words.length = 1 := by cases mode <;> rfl
  unfold Scratch.Apart at apart
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro index member
    simp only [Scratch.place, List.mem_cons, List.not_mem_nil, or_false, VSrc.vgpr.injEq] at member ⊢
    rcases member with same | same | same
    · rw [same]
      omega
    · have := bAvoids.1 index same.symm
      omega
    · have := cAvoids.1 index same.symm
      omega
  · intro index member
    simp only [Scratch.place, List.mem_cons, List.not_mem_nil, or_false, reduceCtorEq, false_or] at member ⊢
    rcases member with same | same
    · have := bAvoids.2 index same.symm
      omega
    · have := cAvoids.2 index same.symm
      omega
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

/-- The source lane numbers and the predicates. -/
theorem shuffle_sources (mode : Shuffle) (t : Scratch) (p : Nat) (b c : VSrc) (r : Regs) (bAvoids : t.Avoids b)
    (cAvoids : t.Avoids c) (apart : t.Apart p) (low : p + 1 < execReg) (free : t.s + 16 ≤ execReg) :
    ∃ r', Run (laneNumber t ++ (t.place [.vgpr t.v, b, c] (t.v + 6) [p]).instrs mode.code) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr (t.v + 6))[lane] = BitVec.ofNat 32
        (lane.val / 32 * 32 + (mode.source (lane.val % 32) (r.vsrc lane b).toNat (r.vsrc lane c).toNat).1)) ∧
      (∀ lane : Fin 64, r'.mask p lane = if r.exec[lane] then
        (mode.source (lane.val % 32) (r.vsrc lane b).toNat (r.vsrc lane c).toNat).2 else r.mask p lane) ∧
      Keeps r r' t.vregs (p :: (p + 1) :: t.sregs) := by
  obtain ⟨r₁, run₁, lanes, keeps₁⟩ := lane_number t r
  have same : r₁.exec = r.exec := keeps₁.sameExec (by simp)
  obtain ⟨size, _, correct⟩ := shuffle_code mode
  replace size : mode.code.words.length = 1 := size
  obtain ⟨r₂, words, flags, run₂, results, writes, masks, keeps₂⟩ :=
    correct (t.place [.vgpr t.v, b, c] (t.v + 6) [p]) r₁
      (shuffle_fits mode t p b c bAvoids cAvoids apart low free) rfl rfl (by cases mode <;> rfl)
  have written : Writes r₁ r₂ (t.v + 6) fun lane => (words lane).getD 0 0 := writes 0 (by omega)
  have read : ∀ source : VSrc, t.Avoids source → ∀ lane : Fin 64, r₁.vsrc lane source = r.vsrc lane source := by
    intro source avoids lane
    refine keeps₁.sameSource source ?_ (by simp) lane
    intro index here
    have := avoids.1 index here
    simp only [List.mem_singleton]
    omega
  have result : ∀ lane : Fin 64, r.exec[lane] = true →
      ((words lane).getD 0 0).toNat = lane.val / 32 * 32 +
        (mode.source (lane.val % 32) (r.vsrc lane b).toNat (r.vsrc lane c).toNat).1 ∧
      flags lane = [(mode.source (lane.val % 32) (r.vsrc lane b).toNat (r.vsrc lane c).toNat).2] := by
    intro lane active
    have number : ((r₁.vgpr t.v)[lane]).toNat = lane.val := by
      rw [lanes lane active, BitVec.toNat_ofNat]
      omega
    have both := results lane ([lane.val / 32 * 32 +
        (mode.choice (lane.val % 32) (r.vsrc lane b).toNat (r.vsrc lane c).toNat).1],
        [(mode.choice (lane.val % 32) (r.vsrc lane b).toNat (r.vsrc lane c).toNat).2]) (by
      change (if ((r₁.vgpr t.v)[lane]).toNat < 64 then some
        ([((r₁.vgpr t.v)[lane]).toNat / 32 * 32 + (mode.choice (((r₁.vgpr t.v)[lane]).toNat % 32)
          (r₁.vsrc lane b).toNat (r₁.vsrc lane c).toNat).1],
        [(mode.choice (((r₁.vgpr t.v)[lane]).toNat % 32) (r₁.vsrc lane b).toNat (r₁.vsrc lane c).toNat).2])
        else none) = _
      rw [number, read b bAvoids, read c cAvoids, ite_eq_left lane.isLt])
    rw [shuffle_choice]
    exact ⟨List.head_eq_of_cons_eq both.1, both.2⟩
  refine ⟨r₂, run₁.append run₂, fun lane active => ?_, fun lane => ?_, ?_⟩
  · rw [written.active lane (by rw [same]; exact active), ← (result lane active).1, BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  · rw [masks 0 p rfl lane, same]
    cases active : r.exec[lane] with
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      exact keeps₁.sameMask p (by simp) (by simp) lane
    | true =>
      simp only [ite_true]
      rw [(result lane active).2]
      rfl
  · have temps : mode.code.temps = 14 := by cases mode <;> rfl
    have maskTemps : mode.code.maskTemps = 1 := by cases mode <;> rfl
    have regs := place_regs t [.vgpr t.v, b, c] (t.v + 6) [p] mode.code (by omega) (by omega)
    refine (keeps₁.append keeps₂).mono ?_ ?_
    · intro index member
      rcases List.mem_append.mp member with before | after
      · rw [List.mem_singleton.mp before, mem_vregs]
        omega
      · rcases regs.1 index after with here | temporary
        · simp only [size, List.range_one, List.map_cons, List.map_nil, List.mem_singleton] at here
          rw [here, mem_vregs]
          omega
        · exact temporary
    · intro index member
      rcases List.mem_append.mp member with before | after
      · cases before
      · rcases regs.2 index after with here | temporary
        · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.not_mem_nil,
            or_false] at here
          rcases here with rfl | rfl <;> simp
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ temporary)

theorem shuffle_row_expected : ShuffleRowExpected := by
  intro mode t dst p a b c r dstAvoids aAvoids bAvoids cAvoids apart low aLow aHigh free
  have outside := dstAvoids.1 dst rfl
  obtain ⟨r₁, run₁, numbers, flags, keeps₁⟩ :=
    shuffle_sources mode t p b c r bAvoids cAvoids apart low free
  unfold Scratch.Apart at apart
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (by
    intro index member
    simp only [List.mem_cons, mem_sregs] at member
    omega)
  have source : ∀ lane : Fin 64, r₁.vsrc lane a = r.vsrc lane a := by
    intro lane
    refine keeps₁.sameSource a ?_ ?_ lane
    · intro index here
      have := aAvoids.1 index here
      simp only [mem_vregs]
      omega
    · intro index here
      have := aAvoids.2 index here
      have : index ≠ p := fun same => aLow (by rw [here, same])
      have : index ≠ p + 1 := fun same => aHigh (by rw [here, same])
      simp only [List.mem_cons, mem_sregs]
      omega
  let number (lane : Fin 64) : Nat := lane.val / 32 * 32 +
    (mode.source (lane.val % 32) (r.vsrc lane b).toNat (r.vsrc lane c).toNat).1
  have bounds : ∀ lane, number lane < 2 ^ 32 := by
    intro lane
    have := choice_small mode (lane.val % 32) (r.vsrc lane b).toNat (r.vsrc lane c).toNat (by omega)
    simp only [number, shuffle_choice]
    omega
  obtain ⟨r₂, run₂, scanned, keeps₂⟩ := scan_run (.integer .or) 0 t (·.val) number a aAvoids free (fun lane => by omega)
    bounds r₁ (by rw [e₁]; exact numbers)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by
    simp only [Scratch.scanSregs, List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₁
  obtain ⟨r₃, run₃, written, keeps₃⟩ := vector_step (r := r₂) (instr := .vop1 .mov dst (.vgpr (t.v + 7)))
    (value := fun lane => (r₂.vgpr (t.v + 7))[lane]) fun _ => rfl
  refine ⟨r₃, (run₁.append run₂).append run₃, fun lane => ⟨?_, fun active other member position => ?_, fun inactive => ?_⟩, ?_⟩
  · rw [keeps₃.sameMask p (by simp) (by simp), keeps₂.sameMask p ?_ ?_, flags lane]
    all_goals
      simp only [Scratch.scanSregs, List.mem_cons, List.not_mem_nil, or_false]
      omega
  · obtain ⟨on, near⟩ := (mem_members r lane other).mp member
    rw [written.active lane (by rw [e₂]; exact active), scanned lane (by rw [e₁]; exact active)]
    simp only [e₁, source]
    refine scan_register r a other on _ ?_
    simp only [number, ← position]
    omega
  · rw [written lane, e₂, inactive]
    simp only [Bool.false_eq_true, ite_false]
    rw [keeps₂.1 dst (by
      simp only [Scratch.scanVregs, List.mem_cons, List.not_mem_nil, or_false]; omega),
      keeps₁.1 dst (by rw [mem_vregs]; omega)]
  · refine ((keeps₁.append keeps₂).append keeps₃).mono ?_ ?_
    · intro index member
      simp only [Scratch.scanVregs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_vregs] at member
      simp only [List.mem_cons, mem_vregs]
      omega
    · intro index member
      simp only [Scratch.scanSregs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, mem_sregs] at member
      simp only [List.mem_cons, mem_sregs]
      omega

end AMDGPU.Lowering.Rows
