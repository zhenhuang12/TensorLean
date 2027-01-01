import AMDGPU.Symbolic.Meaning.GradientLoops
import AMDGPU.Symbolic.MetaTheory.Elements
import AMDGPU.Symbolic.MetaTheory.GradientNumbers
import AMDGPU.Symbolic.MetaTheory.HalfWords

/-! What the checks of `Meaning.GradientLoops` say about the values of a pass. -/

namespace AMDGPU.Symbolic

open Lanes Reconstruct.Numerics

attribute [local irreducible] ones full ofWords pack

variable {G : Graph} {env : Env} {table : NodeTable} {supply : Supply}

/-! ### Selections -/

/-- What the registers hold when a pass starts. `m` and `q` are the numbers of the queries, by row of the block. -/
structure Scores.Hold (scores : Scores) (G : Graph) (env : Env) (m q : Nat → ℚ) : Prop where
  right : scores.choices.table.Right G env
  never : ∀ pair ∈ scores.choices.never, ∀ lane : Fin 64,
    (maskOf (env.regs.sgpr pair.1) (env.regs.sgpr pair.2))[lane] = false
  loads : ∀ entry ∈ scores.choices.table.loads, ∀ lane : Fin 64,
    (entry.2.tensor = scores.sums → F32.number? (G.value env entry.1 lane) =
      some (m ((Lanes.lane entry.2.column lane + entry.2.delta) / 4))) ∧
    (entry.2.tensor = scores.deltas → F32.number? (G.value env entry.1 lane) =
      some (q ((Lanes.lane entry.2.column lane + entry.2.delta) / 4)))
  held : ∀ entry ∈ scores.held, ∀ lane : Fin 64,
    (entry.2.1 = scores.sums → F32.number? (env.regs.vgpr entry.1)[lane] = some (m (rightRow entry.2.2 lane))) ∧
    (entry.2.1 = scores.deltas → F32.number? (env.regs.vgpr entry.1)[lane] = some (q (rightRow entry.2.2 lane)))

theorem select_value (wf : G.Wf) {id condition a b : Id} (found : G.get id = some ⟨.lanes .select, [condition, a, b]⟩)
    (lane : Fin 64) : G.value env id lane = if G.value env condition lane = 0 then G.value env b lane else
      G.value env a lane := by
  rw [Graph.value_of_get env wf found]
  rfl

theorem Graph.enabled_sound (wf : G.Wf) (right : table.Right G env) (lane : Fin 64) : ∀ (fuel : Nat) (id : Id),
    G.value env (G.enabled table fuel id) lane = G.value env id lane
  | 0, _ => rfl
  | fuel + 1, id => by
    unfold Graph.enabled
    split
    · rename_i condition a b found
      cases holds : table.holds condition with
      | false => rfl
      | true =>
        rw [cond_true, enabled_sound wf right lane fuel a, select_value wf found, ite_eq_right (right.holds holds lane)]
    · rfl

variable {scores : Scores} {m q : Nat → ℚ}

theorem not_infinite {bits : Word} {value : ℚ} (number : F32.number? bits = some value) :
    F32.equal 0xff800000 bits = false := by
  obtain ⟨sign, magnitude, decoded, -⟩ := decode_of_number number
  have bottom : F32.decode (0xff800000 : Word) = .inf true := by decide
  have below : F32.less 0xff800000 bits = true := by
    unfold F32.less
    rw [decoded, bottom]
    rfl
  simp only [F32.equal, below, Bool.not_true, Bool.and_false, Bool.false_and]

theorem Graph.chosen_sound (wf : G.Wf) (holds : scores.Hold G env m q) {condition : Id} {b : Bool}
    (found : G.chosen scores.choices scores.sums condition = some b) (lane : Fin 64) :
    G.value env condition lane ≠ 0 ↔ b = true := by
  unfold Graph.chosen at found
  cases known : scores.choices.table.holds condition with
  | true =>
    rw [known, cond_true] at found
    cases found
    exact iff_of_true (holds.right.holds known lane) rfl
  | false =>
    rw [known, cond_false] at found
    split at found
    · rename_i compared node
      split at found
      · rename_i infinity sum node'
        cases test : (scores.choices.table.number infinity).any (·.beq (0xff800000 * Lanes.ones)) &&
            (entryOf scores.choices.table.loads (G.enabled scores.choices.table 2 sum)).any (·.tensor.beq scores.sums) with
        | false => rw [test] at found; cases found
        | true =>
          rw [test, cond_true] at found
          cases found
          rw [Bool.and_eq_true] at test
          obtain ⟨number, listed, same⟩ := (Option.any_eq_true _ _).mp test.1
          rw [Nat.eq_of_beq_eq_true same] at listed
          have left := holds.right.same (word := 0xff800000) listed lane
          obtain ⟨load, there, tensor⟩ := (Option.any_eq_true _ _).mp test.2
          have number := (holds.loads _ (entryOf_mem there) lane).1 (Nat.eq_of_beq_eq_true tensor)
          rw [Graph.enabled_sound wf holds.right lane] at number
          have value : G.value env compared lane = 1 := by
            rw [← Graph.enabled_sound wf holds.right lane 2 compared, Graph.value_of_get env wf node']
            show flag (!F32.equal (G.value env infinity lane) (G.value env sum lane)) = 1
            rw [left, not_infinite number]
            rfl
          refine iff_of_true ?_ rfl
          rw [Graph.value_of_get env wf node]
          show flag (G.value env compared lane != 0) ≠ 0
          rw [value]
          decide
      · cases found
    · rename_i low high node
      obtain ⟨never, listed, found⟩ := Option.bind_eq_some_iff.mp found
      cases test : G.isSgpr never.1 low && G.isSgpr never.2 high with
      | false => rw [test] at found; cases found
      | true =>
        rw [test, cond_true] at found
        cases found
        rw [Bool.and_eq_true] at test
        refine iff_of_false (not_not.mpr ?_) (by decide)
        rw [Graph.value_of_get env wf node]
        show flag (maskOf (G.value env low lane) (G.value env high lane))[lane] = 0
        rw [Graph.isSgpr_value env wf test.1, Graph.isSgpr_value env wf test.2, holds.never _ listed lane]
        rfl
    · cases found

theorem Graph.settled_sound (wf : G.Wf) (holds : scores.Hold G env m q) (lane : Fin 64) : ∀ (fuel : Nat) (id : Id),
    G.value env (G.settled scores.choices scores.sums fuel id) lane = G.value env id lane
  | 0, _ => rfl
  | fuel + 1, id => by
    unfold Graph.settled
    split
    · rename_i condition a b found
      split
      · rename_i known
        rw [settled_sound wf holds lane fuel a, select_value wf found,
          ite_eq_right ((Graph.chosen_sound wf holds known lane).mpr rfl)]
      · rename_i known
        rw [settled_sound wf holds lane fuel b, select_value wf found,
          ite_eq_left (not_not.mp fun some => Bool.false_ne_true ((Graph.chosen_sound wf holds known lane).mp some))]
      · rfl
    · rfl

/-! ### Weights and gradients -/

theorem Graph.scoreOf_sound (wf : G.Wf) (holds : scores.Hold G env m q) {id dot sum : Id}
    (found : G.scoreOf scores.choices scores.sums scores.scale id = some (dot, sum)) (lane : Fin 64) :
    G.value env id lane = exponential .gfx950 (device .gfx950) (F32.fma .gfx950 (env.regs.sgpr scores.scale)
      (G.value env dot lane) (F32.negate .gfx950 (G.value env sum lane))) := by
  unfold Graph.scoreOf at found
  dsimp only at found
  split at found
  · rename_i power node
    split at found
    · rename_i natural base node₁
      cases test : (scores.choices.table.number base).any (·.beq (0x3fb8aa3b * Lanes.ones)) with
      | false => rw [test] at found; cases found
      | true =>
        rw [test, cond_true] at found
        obtain ⟨number, listed, same⟩ := (Option.any_eq_true _ _).mp test
        rw [Nat.eq_of_beq_eq_true same] at listed
        have log := holds.right.same (word := 0x3fb8aa3b) listed lane
        split at found
        · rename_i factor dot' minus node₂
          cases scale : G.isSgpr scores.scale factor with
          | false => rw [scale] at found; cases found
          | true =>
            rw [scale, cond_true] at found
            split at found
            · rename_i sum' node₃
              cases found
              have step := G.settled_sound wf holds lane 6
              rw [← step id, Graph.value_of_get env wf node]
              show (device .gfx950).exp2 (G.value env power lane) = _
              rw [← step power, Graph.value_of_get env wf node₁]
              show (device .gfx950).exp2 (F32.mul .gfx950 (G.value env natural lane) (G.value env base lane)) = _
              rw [log, ← step natural, Graph.value_of_get env wf node₂]
              show (device .gfx950).exp2 (F32.mul .gfx950 (F32.fma .gfx950 (G.value env factor lane)
                (G.value env dot' lane) (G.value env minus lane)) _) = _
              rw [Graph.isSgpr_value env wf scale, ← step minus, Graph.value_of_get env wf node₃, step dot', step sum']
              rfl
            · cases found
        · cases found
    · cases found
  · cases found

theorem Graph.gradientOf_sound (wf : G.Wf) (holds : scores.Hold G env m q) {id weight dot delta : Id}
    (found : G.gradientOf scores.choices scores.sums id = some (weight, dot, delta)) (lane : Fin 64) :
    G.value env id lane = F32.mul .gfx950 (G.value env weight lane) (F32.add .gfx950 (G.value env dot lane)
      (F32.negate .gfx950 (G.value env delta lane))) := by
  unfold Graph.gradientOf at found
  dsimp only at found
  split at found
  · rename_i weight' factor node
    split at found
    · rename_i dot' minus node₁
      split at found
      · rename_i delta' node₂
        cases found
        have step := G.settled_sound wf holds lane 6
        rw [← step id, Graph.value_of_get env wf node]
        show F32.mul .gfx950 (G.value env weight' lane) (G.value env factor lane) = _
        rw [← step factor, Graph.value_of_get env wf node₁]
        show F32.mul .gfx950 (G.value env weight' lane)
          (F32.add .gfx950 (G.value env dot' lane) (G.value env minus lane)) = _
        rw [← step minus, Graph.value_of_get env wf node₂, step weight', step dot', step delta']
        rfl
      · cases found
    · cases found
  · cases found

theorem Graph.queryFits_sound (wf : G.Wf) (holds : scores.Hold G env m q) {tensor : Nat} {id : Id} {row : Nat → Nat}
    (fits : G.queryFits scores tensor id row = true) (lane : Fin 64) :
    (tensor = scores.sums → F32.number? (G.value env id lane) = some (m (row lane))) ∧
      (tensor = scores.deltas → F32.number? (G.value env id lane) = some (q (row lane))) := by
  unfold Graph.queryFits at fits
  split at fits
  · rename_i load listed
    rw [Bool.and_eq_true] at fits
    have same := Nat.eq_of_beq_eq_true fits.1
    have here := Nat.eq_of_beq_eq_true (List.all_eq_true.mp fits.2 lane (List.mem_range.mpr lane.isLt))
    rw [← same, ← here]
    exact holds.loads _ (entryOf_mem listed) lane
  · split at fits
    · rename_i register node
      split at fits
      · rename_i held wave listed
        rw [Bool.and_eq_true] at fits
        have same := Nat.eq_of_beq_eq_true fits.1
        have here := Nat.eq_of_beq_eq_true (List.all_eq_true.mp fits.2 lane (List.mem_range.mpr lane.isLt))
        rw [← same, ← here, Graph.value_of_get env wf node]
        exact holds.held _ (entryOf_mem listed) lane
      · cases fits
    · cases fits

/-- The word is the weight of the score in `dot`. -/
def WeightOf (scale dot : Word) (sum : ℚ) (word : Word) : Prop := ∃ bits, F32.number? bits = some sum ∧
  word = exponential .gfx950 (device .gfx950) (F32.fma .gfx950 scale dot (F32.negate .gfx950 bits))

theorem Graph.weightFits_sound (wf : G.Wf) (holds : scores.Hold G env m q) {row : Nat → Nat} {dot id : Id}
    (fits : G.weightFits scores row dot id = true) (lane : Fin 64) :
    WeightOf (env.regs.sgpr scores.scale) (G.value env dot lane) (m (row lane)) (G.value env id lane) := by
  unfold Graph.weightFits at fits
  split at fits
  · rename_i dot' sum found
    rw [Bool.and_eq_true] at fits
    obtain rfl := Nat.eq_of_beq_eq_true fits.1
    exact ⟨_, (Graph.queryFits_sound wf holds fits.2 lane).1 rfl, Graph.scoreOf_sound wf holds found lane⟩
  · cases fits

theorem Graph.gradientFits_sound (wf : G.Wf) (holds : scores.Hold G env m q) {row : Nat → Nat} {dot id : Id}
    {weight : Id → Bool} (fits : G.gradientFits scores row dot weight id = true) (lane : Fin 64) :
    ∃ w, weight w = true ∧ ∃ bits, F32.number? bits = some (q (row lane)) ∧ G.value env id lane =
      F32.mul .gfx950 (G.value env w lane) (F32.add .gfx950 (G.value env dot lane) (F32.negate .gfx950 bits)) := by
  unfold Graph.gradientFits at fits
  split at fits
  · rename_i w dot' delta found
    simp only [Bool.and_eq_true] at fits
    obtain rfl := Nat.eq_of_beq_eq_true fits.2.1
    exact ⟨w, fits.1, _, (Graph.queryFits_sound wf holds fits.2.2 lane).2 rfl, Graph.gradientOf_sound wf holds found lane⟩
  · cases fits

theorem Graph.maskedOf_sound (wf : G.Wf) {mask : SReg × SReg} {id weight compared : Id}
    (found : G.maskedOf mask id = some (weight, compared)) {lane : Fin 64}
    (on : (maskOf (env.regs.sgpr mask.1) (env.regs.sgpr mask.2))[lane] = true) :
    G.value env id lane = if G.value env compared lane = 0 then 0 else G.value env weight lane := by
  unfold Graph.maskedOf at found
  split at found
  · rename_i condition weight' zero node
    split at found
    · rename_i first second node₁
      split at found
      · rename_i low high compared' node₂ node₃
        cases test : G.isSgpr mask.1 low && (G.isSgpr mask.2 high && (G.const? zero).any (·.beq 0)) with
        | false => rw [test] at found; cases found
        | true =>
          rw [test, cond_true] at found
          cases found
          simp only [Bool.and_eq_true] at test
          obtain ⟨number, known, same⟩ := (Option.any_eq_true _ _).mp test.2.2
          rw [Nat.eq_of_beq_eq_true same] at known
          have none : G.value env zero lane = 0 := by rw [Graph.value_of_get env wf (Graph.const?_get known)]; rfl
          rw [select_value wf node, none, Graph.value_of_get env wf node₁]
          show (if G.value env first lane &&& G.value env second lane = 0 then _ else _) = _
          rw [Graph.value_of_get env wf node₂, Graph.value_of_get env wf node₃]
          show (if flag (maskOf (G.value env low lane) (G.value env high lane))[lane] &&&
            flag (G.value env compared lane != 0) = 0 then _ else _) = _
          rw [Graph.isSgpr_value env wf test.1, Graph.isSgpr_value env wf test.2.1, on]
          by_cases empty : G.value env compared lane = 0
          · simp [empty, flag]
          · have : (G.value env compared lane != 0) = true := by simpa using empty
            rw [this, ite_eq_right empty]
            rfl
      · cases found
    · cases found
  · cases found

/-- A comparison of rows in a block with the number of rows. -/
theorem below_rows {atoms : Nat → Word} {forms : Log (Option Wide)} (known : Wide.Known? atoms env G forms)
    {row limit block rows digit : Nat} (form : (forms.get row).join = some ⟨digit, [(block, 64 * ones)]⟩)
    (bound : (forms.get limit).join = some (Wide.same ⟨0, [(rows, 1)]⟩)) (packed : (⟨digit, []⟩ : Wide).packed = true)
    (few : 64 * (atoms block).toNat + 64 ≤ 2 ^ 31) (small : (atoms rows).toNat < 2 ^ 31) (lane : Fin 64)
    (digitSmall : Lanes.lane digit lane < 64) :
    (G.value env row lane).slt (G.value env limit lane) =
      decide (64 * (atoms block).toNat + Lanes.lane digit lane < (atoms rows).toNat) := by
  obtain ⟨words, digitEq, digitAt⟩ := Elements.packed_words packed
  have place : G.value env row lane = words lane + 64 * atoms block := by
    have coefficient : 64 * ones = ofWords fun _ => (64 : Word) := Elements.small_words (by decide)
    have stands : Wide.Stands atoms ⟨digit, [(block, 64 * ones)]⟩ fun lane => words lane + 64 * atoms block :=
      ⟨⟨words, [(block, fun _ => 64)]⟩, digitEq, by rw [coefficient]; rfl, fun lane => by
        simp [Wide.Form.sum, BitVec.add_comm]⟩
    exact congrFun ((known _ _ form).unique stands) lane
  have limitEq : G.value env limit lane = atoms rows := by
    rw [(known _ _ bound).unique (Wide.same_stands _)]
    simp [Affine.value]
  have wordSmall : (words lane).toNat < 64 := by rw [← digitAt]; exact digitSmall
  have number : (G.value env row lane).toNat = 64 * (atoms block).toNat + Lanes.lane digit lane := by
    rw [place, digitAt, BitVec.toNat_add, BitVec.toNat_mul]
    show ((words lane).toNat + 64 * (atoms block).toNat % 2 ^ 32) % 2 ^ 32 = _
    omega
  rw [limitEq, BitVec.slt_eq_decide, BitVec.toInt_eq_toNat_of_lt (by omega), BitVec.toInt_eq_toNat_of_lt (by omega), number]
  exact decide_eq_decide.mpr (by omega)

/-- A gradient in the second loop, whose weight is 0 for the keys behind the end. -/
theorem Graph.hiddenFits_sound {atoms : Nat → Word} {forms : Log (Option Wide)} (wf : G.Wf)
    (known : Wide.Known? atoms env G forms) (holds : scores.Hold G env m q) {mask : SReg × SReg} {block rows : Nat}
    {key query : Nat → Nat} {dot id : Id} (fits : G.hiddenFits scores mask forms block rows key query dot id = true)
    (lane : Fin 64) (on : (maskOf (env.regs.sgpr mask.1) (env.regs.sgpr mask.2))[lane] = true)
    (few : 64 * (atoms block).toNat + 64 ≤ 2 ^ 31) (small : (atoms rows).toNat < 2 ^ 31)
    (multiple : (atoms rows).toNat % 16 = 0) (keySmall : key lane < 64) :
    if 64 * (atoms block).toNat + key lane < (atoms rows).toNat then
      WeightOf (env.regs.sgpr scores.scale) (G.value env dot lane) (m (query lane)) (G.value env id lane)
    else G.value env id lane = 0 := by
  unfold Graph.hiddenFits at fits
  split at fits
  · rename_i weight compared found
    rw [Bool.and_eq_true] at fits
    have value := Graph.maskedOf_sound wf found on
    have weighted := Graph.weightFits_sound wf holds fits.1 lane
    have fits := fits.2
    split at fits
    · rename_i row limit node
      rw [Bool.and_eq_true, beq_iff_eq] at fits
      have bound := fits.1
      have fits := fits.2
      split at fits
      · rename_i digit atom factor form
        simp only [Bool.and_eq_true] at fits
        obtain ⟨same, scaled, packed, near⟩ := fits
        obtain rfl := Nat.eq_of_beq_eq_true same
        rw [Nat.eq_of_beq_eq_true scaled] at form
        have near := Nat.eq_of_beq_eq_true (List.all_eq_true.mp near lane (List.mem_range.mpr lane.isLt))
        have less := below_rows known form bound packed few small lane (by omega)
        have compare : G.value env compared lane = 0 ↔ ¬64 * (atoms atom).toNat + key lane < (atoms rows).toNat := by
          rw [← Graph.enabled_sound wf holds.right lane 2 compared, Graph.value_of_get env wf node]
          show flag ((G.value env row lane).slt (G.value env limit lane)) = 0 ↔ _
          rw [less]
          by_cases below : 64 * (atoms atom).toNat + Lanes.lane digit lane < (atoms rows).toNat
          · rw [decide_eq_true below]
            refine iff_of_false (by decide) (not_not.mpr ?_)
            omega
          · rw [decide_eq_false below]
            refine iff_of_true rfl ?_
            omega
        split
        · rename_i below
          rw [value, ite_eq_right fun none => compare.mp none below]
          exact weighted
        · rename_i above
          rw [value, ite_eq_left (compare.mpr above)]
      · cases fits
    · cases fits
  · cases fits

end AMDGPU.Symbolic
