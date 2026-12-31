import AMDGPU.Lowering.Instr.StraightSpec
import AMDGPU.Lowering.Instr.Move

/-!
Straight-line code computes in each active lane what `Code.eval` gives. A PTX instruction is then a
statement about words.
-/

namespace AMDGPU.Lowering.Rows

/-- The results of the steps so far in one lane. -/
structure Env where
  words : List Word := []
  masks : List Bool := []

section Eval

variable (sources : List Word) (predicates : List Bool)

def Arg.eval (env : Env) : Arg → Word
  | .src index => sources.getD index 0
  | .tmp index => env.words.getD index 0
  | .lit value => value

def MaskArg.eval (env : Env) : MaskArg → Bool
  | .src index => predicates.getD index false
  | .tmp index => env.masks.getD index false

def maskOp : SOp64 → Bool → Bool → Bool
  | .or, a, b => a || b
  | .andn2, a, b => a && !b
  | .xor, a, b => a ^^ b
  | .nor, a, b => !(a || b)
  | .orn2, a, b => a || !b

def wideWords (value : BitVec 64) : List Word := [value.extractLsb' 0 32, value.extractLsb' 32 32]

/-- The new results of a step. `active` is the lane's bit of `EXEC`. -/
def Step.eval (active : Bool) (env : Env) : Step → List Word × List Bool
  | .op1 op a => ([op.eval (a.eval sources env)], [])
  | .op2 op a b => ([op.eval (a.eval sources env) (b.eval sources env)], [])
  | .op3 op a b c => ([op.eval (a.eval sources env) (b.eval sources env) (c.eval sources env)], [])
  | .select no yes m =>
    ([if m.eval predicates env then yes.eval sources env else no.eval sources env], [])
  | .shift op amount value =>
    (wideWords (op.eval (amount.eval sources env)
      (env.words.getD (value + 1) 0 ++ env.words.getD value 0)), [])
  | .cmp op a b => ([], [active && op.eval (a.eval sources env) (b.eval sources env)])
  | .carry subtract a b carryIn =>
    let result := (if subtract then Ops.subbU32 else Ops.addcU32) (a.eval sources env)
      (b.eval sources env) (carryIn.any (·.eval predicates env))
    ([result.1], [active && result.2])
  | .mask op a b => ([], [maskOp op (a.eval predicates env) (b.eval predicates env)])
  | .maskAnd a b => ([], [a.eval predicates env && b.eval predicates env])

def evalSteps (active : Bool) (env : Env) : List Step → Env
  | [] => env
  | step :: rest =>
    let new := step.eval sources predicates active env
    evalSteps active ⟨env.words ++ new.1, env.masks ++ new.2⟩ rest

end Eval

/-- The result words and predicates in an active lane. -/
def Code.eval (code : Code) (sources : List Word) (predicates : List Bool) : List Word × List Bool :=
  let env := evalSteps sources predicates true {} code.steps
  (code.words.map (·.eval sources env), code.masks.map (env.masks.getD · false))

theorem Step.eval_length (sources : List Word) (predicates : List Bool) (active : Bool) (env : Env)
    (step : Step) : (step.eval sources predicates active env).1.length = step.words ∧
      (step.eval sources predicates active env).2.length = step.masks := by
  cases step <;> simp [Step.eval, Step.words, Step.masks, wideWords]

theorem mask_eq (r r' : Regs) (low : Nat) (lane : Fin 64) (first : r'.sgpr low = r.sgpr low)
    (second : r'.sgpr (low + 1) = r.sgpr (low + 1)) : r'.mask low lane = r.mask low lane := by
  simp [Regs.mask, Regs.pair, first, second]

theorem exec_mask (r : Regs) (lane : Fin 64) : r.exec[lane] = r.mask execReg lane := by
  simp [Regs.exec, Regs.mask]

theorem exec_eq (r r' : Regs) (first : r'.sgpr execReg = r.sgpr execReg)
    (second : r'.sgpr (execReg + 1) = r.sgpr (execReg + 1)) : r'.exec = r.exec := by
  simp [Regs.exec, Regs.pair, first, second]

theorem vsrc_eq (r r' : Regs) (lane : Fin 64) (source : VSrc)
    (vector : ∀ index : Nat, source = .vgpr index → r'.vgpr index = r.vgpr index)
    (scalar : ∀ index : Nat, source = .scalar (.reg index) → r'.sgpr index = r.sgpr index) :
    r'.vsrc lane source = r.vsrc lane source := by
  rcases source with index | ⟨index⟩ | value
  · simp [vector index rfl]
  · simpa [Regs.ssrc] using scalar index rfl
  · rfl

/-- What holds between steps. `words` and `masks` count the temporaries in use. -/
structure Holds (place : Placement) (r₀ r : Regs) (env : Fin 64 → Env) (words masks : Nat) : Prop where
  word : ∀ lane : Fin 64, r₀.exec[lane] = true → ∀ index < words,
    (r.vgpr (place.temp + index))[lane] = (env lane).words.getD index 0
  mask : ∀ lane : Fin 64, ∀ index < masks,
    r.mask (place.maskTemp + 2 * index) lane = (env lane).masks.getD index false
  idle : ∀ lane : Fin 64, r₀.exec[lane] = false → ∀ index : Nat,
    (r.vgpr index)[lane] = (r₀.vgpr index)[lane]
  vkeep : ∀ index : Nat, index < place.temp ∨ place.temp + words ≤ index → r.vgpr index = r₀.vgpr index
  skeep : ∀ index : Nat, index < place.maskTemp ∨ place.maskTemp + 2 * masks ≤ index →
    r.sgpr index = r₀.sgpr index
  wordCount : ∀ lane, (env lane).words.length = words
  maskCount : ∀ lane, (env lane).masks.length = masks

/-- Operands and `EXEC` stay clear of the temporaries, of which there are at most `words` and `masks`. -/
structure Clear (place : Placement) (words masks : Nat) : Prop where
  source : ∀ index : Nat, VSrc.vgpr index ∈ place.sources →
    index < place.temp ∨ place.temp + words ≤ index
  scalar : ∀ index : Nat, VSrc.scalar (.reg index) ∈ place.sources →
    index < place.maskTemp ∨ place.maskTemp + 2 * masks ≤ index
  predicate : ∀ low ∈ place.predicates,
    low + 1 < place.maskTemp ∨ place.maskTemp + 2 * masks ≤ low
  exec : place.maskTemp + 2 * masks ≤ execReg

/-- Operands of a step are earlier results. -/
def Arg.Before (words : Nat) : Arg → Prop | .tmp index => index < words | _ => True

def MaskArg.Before (masks predicates : Nat) : MaskArg → Prop
  | .tmp index => index < masks
  | .src index => index < predicates

instance (words : Nat) (a : Arg) : Decidable (a.Before words) := by
  cases a <;> unfold Arg.Before <;> infer_instance

instance (masks predicates : Nat) (a : MaskArg) : Decidable (a.Before masks predicates) := by
  cases a <;> unfold MaskArg.Before <;> infer_instance

def Step.Before (words masks predicates : Nat) : Step → Prop
  | .op1 _ a => a.Before words
  | .op2 _ a b | .cmp _ a b => a.Before words ∧ b.Before words
  | .op3 _ a b c => a.Before words ∧ b.Before words ∧ c.Before words
  | .select no yes m => no.Before words ∧ yes.Before words ∧ m.Before masks predicates
  | .shift _ amount value => amount.Before words ∧ value + 1 < words
  | .carry _ a b carryIn => a.Before words ∧ b.Before words ∧
    match carryIn with | some m => m.Before masks predicates | none => True
  | .mask _ a b | .maskAnd a b => a.Before masks predicates ∧ b.Before masks predicates

instance (words masks predicates : Nat) (step : Step) :
    Decidable (step.Before words masks predicates) := by
  cases step <;> unfold Step.Before <;> try infer_instance
  rename_i carryIn
  cases carryIn <;> infer_instance

/-- Every step only uses earlier results. -/
def Ordered (predicates : Nat) : Nat → Nat → List Step → Prop
  | _, _, [] => True
  | words, masks, step :: rest =>
    step.Before words masks predicates ∧
      Ordered predicates (words + step.words) (masks + step.masks) rest

instance decidableOrdered (predicates : Nat) : ∀ (words masks : Nat) (steps : List Step),
    Decidable (Ordered predicates words masks steps)
  | _, _, [] => isTrue trivial
  | words, masks, step :: rest =>
    have := decidableOrdered predicates (words + step.words) (masks + step.masks) rest
    inferInstanceAs (Decidable (_ ∧ _))

theorem getD_push {α : Type} (list new : List α) (index : Nat) (default : α)
    (bound : index < list.length) : (list ++ new).getD index default = list.getD index default := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left bound]

theorem getD_last {α : Type} (list : List α) (last default : α) :
    (list ++ [last]).getD list.length default = last := by
  simp [List.getD_eq_getElem?_getD]

section Steps

variable {place : Placement} {r₀ r : Regs} {env : Fin 64 → Env} {words masks wordTotal maskTotal : Nat}

theorem Holds.exec (holds : Holds place r₀ r env words masks) (clear : Clear place wordTotal maskTotal)
    (fewer : masks ≤ maskTotal) : r.exec = r₀.exec := by
  have := clear.exec
  exact exec_eq _ _ (holds.skeep _ (.inr (by omega))) (holds.skeep _ (.inr (by omega)))

theorem Holds.arg (holds : Holds place r₀ r env words masks) (clear : Clear place wordTotal maskTotal)
    (fewWords : words ≤ wordTotal) (fewMasks : masks ≤ maskTotal) (lane : Fin 64)
    (active : r₀.exec[lane] = true) (a : Arg) (before : a.Before words) :
    r.vsrc lane (place.arg a) = a.eval (place.sources.map (r₀.vsrc lane)) (env lane) := by
  cases a with
  | lit value => rfl
  | tmp index => exact holds.word lane active index before
  | src index =>
    simp only [Placement.arg, Arg.eval, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases found : place.sources[index]? with
    | none => rfl
    | some source =>
      have member := List.mem_of_getElem? found
      exact vsrc_eq _ _ _ _
        (fun register same => holds.vkeep _ ((clear.source register (same ▸ member)).imp_right
          fun bound => Nat.le_trans (Nat.add_le_add_left fewWords _) bound))
        (fun register same => holds.skeep _ ((clear.scalar register (same ▸ member)).imp_right
          fun bound => Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 fewMasks) _) bound))

theorem Holds.maskArg (holds : Holds place r₀ r env words masks)
    (clear : Clear place wordTotal maskTotal) (fewMasks : masks ≤ maskTotal) (lane : Fin 64)
    (a : MaskArg) (before : a.Before masks place.predicates.length) :
    r.mask (place.maskArg a) lane = a.eval (place.predicates.map (r₀.mask · lane)) (env lane) := by
  cases a with
  | tmp index => exact holds.mask lane index before
  | src index =>
    have bound : index < place.predicates.length := before
    simp only [Placement.maskArg, MaskArg.eval, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem bound, Option.getD_some, Option.map_some]
    have apart := clear.predicate _ (List.getElem_mem bound)
    have low : place.predicates[index] < place.maskTemp ∨
        place.maskTemp + 2 * masks ≤ place.predicates[index] := by omega
    have high : place.predicates[index] + 1 < place.maskTemp ∨
        place.maskTemp + 2 * masks ≤ place.predicates[index] + 1 := by omega
    exact mask_eq _ _ _ _ (holds.skeep _ low) (holds.skeep _ high)

/-- The writes of a vector step that yields words `value` in the next temporaries. -/
def newWords (place : Placement) (r : Regs) (from_ : Nat) (values : List (Fin 64 → Word)) :
    List RegWrite :=
  values.zipIdx.map fun entry =>
    .v (place.temp + from_ + entry.2) r.exec (Vector.ofFn entry.1)

/-- One new word per lane. -/
theorem Holds.pushWord (holds : Holds place r₀ r env words masks) (same : r.exec = r₀.exec)
    (value new : Fin 64 → Word) (agree : ∀ lane : Fin 64, r₀.exec[lane] = true → value lane = new lane) :
    Holds place r₀ (r.set (.v (place.temp + words) r.exec (Vector.ofFn value)))
      (fun lane => ⟨(env lane).words ++ [new lane], (env lane).masks⟩) (words + 1) masks where
  word lane active index bound := by
    have count := holds.wordCount lane
    rcases Nat.lt_succ_iff_lt_or_eq.mp bound with older | rfl
    · have other : place.temp + index ≠ place.temp + words := by omega
      rw [getD_push _ _ _ _ (count ▸ older), ← holds.word lane active index older, vgpr_set_v,
        ite_eq_right other]
    · have on : r.exec[lane.val] = true := by simpa [same] using active
      subst count
      rw [getD_last]
      simp [on, agree lane active]
  mask := holds.mask
  idle lane inactive index := by
    have off : r.exec[lane.val] = false := by simpa [same] using inactive
    have := holds.idle lane inactive index
    by_cases here : index = place.temp + words
    · subst here
      simpa [off] using this
    · simpa [here] using this
  vkeep index outside := by
    have here : index ≠ place.temp + words := by omega
    simpa [here] using holds.vkeep index (by omega)
  skeep := holds.skeep
  wordCount lane := by simp [holds.wordCount lane]
  maskCount := holds.maskCount

theorem getLsbD_ofFnLE (bits : Fin 64 → Bool) (lane : Fin 64) :
    (BitVec.ofFnLE bits).getLsbD lane = bits lane := by
  simp

theorem mask_writeS64 (r : Regs) (dst : Nat) (bits : BitVec 64) (lane : Fin 64) :
    (r.setAll (writeS64 dst bits)).mask dst lane = bits.getLsbD lane := by
  rw [Regs.mask, pair_setAll_writeS64]

theorem sgpr_writeS64 (r : Regs) (dst index : Nat) (bits : BitVec 64) (low : index ≠ dst)
    (high : index ≠ dst + 1) : (r.setAll (writeS64 dst bits)).sgpr index = r.sgpr index := by
  simp [writeS64, low, high]

/-- One new mask. -/
theorem Holds.pushMask (holds : Holds place r₀ r env words masks) (bits : BitVec 64)
    (new : Fin 64 → Bool) (agree : ∀ lane : Fin 64, bits.getLsbD lane = new lane) :
    Holds place r₀ (r.setAll (writeS64 (place.maskTemp + 2 * masks) bits))
      (fun lane => ⟨(env lane).words, (env lane).masks ++ [new lane]⟩) words (masks + 1) where
  word := holds.word
  mask lane index bound := by
    have count := holds.maskCount lane
    rcases Nat.lt_succ_iff_lt_or_eq.mp bound with older | rfl
    · rw [mask_eq _ _ _ _ (sgpr_writeS64 _ _ _ _ (by omega) (by omega))
        (sgpr_writeS64 _ _ _ _ (by omega) (by omega)), holds.mask lane index older]
      exact (getD_push _ _ _ _ (count ▸ older)).symm
    · subst count
      rw [mask_writeS64, agree, getD_last]
  idle := holds.idle
  vkeep := holds.vkeep
  skeep index outside := by
    rw [sgpr_writeS64 _ _ _ _ (by omega) (by omega)]
    exact holds.skeep index (by omega)
  wordCount := holds.wordCount
  maskCount lane := by simp [holds.maskCount lane]

theorem Holds.scc (holds : Holds place r₀ r env words masks) (value : Bool) :
    Holds place r₀ (r.set (.scc value)) env words masks :=
  ⟨holds.word, holds.mask, holds.idle, holds.vkeep, holds.skeep, holds.wordCount, holds.maskCount⟩

theorem setAll_append (r : Regs) (first second : List RegWrite) :
    r.setAll (first ++ second) = (r.setAll first).setAll second := List.foldl_append ..

/-- A step's instruction does what `Step.eval` says. -/
theorem Holds.step (holds : Holds place r₀ r env words masks)
    (clear : Clear place wordTotal maskTotal) (step : Step)
    (fewWords : words + step.words ≤ wordTotal) (fewMasks : masks + step.masks ≤ maskTotal)
    (before : step.Before words masks place.predicates.length) :
    ∃ writes, (∀ next, (place.emit words masks step).effect r next = .regs writes next) ∧
      Holds place r₀ (r.setAll writes)
        (fun lane =>
          let new := step.eval (place.sources.map (r₀.vsrc lane))
            (place.predicates.map (r₀.mask · lane)) r₀.exec[lane] (env lane)
          ⟨(env lane).words ++ new.1, (env lane).masks ++ new.2⟩)
        (words + step.words) (masks + step.masks) := by
  have same := holds.exec clear (by omega)
  have word := holds.arg clear (by omega) (by omega)
  have bit := holds.maskArg clear (by omega)
  let sources (lane : Fin 64) := place.sources.map (r₀.vsrc lane)
  let predicates (lane : Fin 64) := place.predicates.map (r₀.mask · lane)
  cases step with
  | op1 op a =>
    refine ⟨_, fun _ => rfl, ?_⟩
    have := holds.pushWord same (fun lane => op.eval (r.vsrc lane (place.arg a)))
      (fun lane => op.eval (a.eval (sources lane) (env lane))) fun lane active => by
        rw [word lane active a before]
    simp only [Step.eval, List.append_nil]
    exact this
  | op2 op a b =>
    refine ⟨_, fun _ => rfl, ?_⟩
    have := holds.pushWord same
      (fun lane => op.eval (r.vsrc lane (place.arg a)) (r.vsrc lane (place.arg b)))
      (fun lane => op.eval (a.eval (sources lane) (env lane)) (b.eval (sources lane) (env lane)))
      fun lane active => by rw [word lane active a before.1, word lane active b before.2]
    simp only [Step.eval, List.append_nil]
    exact this
  | op3 op a b c =>
    refine ⟨_, fun _ => rfl, ?_⟩
    have := holds.pushWord same
      (fun lane => op.eval (r.vsrc lane (place.arg a)) (r.vsrc lane (place.arg b))
        (r.vsrc lane (place.arg c)))
      (fun lane => op.eval (a.eval (sources lane) (env lane)) (b.eval (sources lane) (env lane))
        (c.eval (sources lane) (env lane)))
      fun lane active => by
        rw [word lane active a before.1, word lane active b before.2.1,
          word lane active c before.2.2]
    simp only [Step.eval, List.append_nil]
    exact this
  | select no yes m =>
    refine ⟨_, fun _ => rfl, ?_⟩
    have := holds.pushWord same
      (fun lane => if r.mask (place.maskArg m) lane then r.vsrc lane (place.arg yes)
        else r.vsrc lane (place.arg no))
      (fun lane => if m.eval (predicates lane) (env lane) then yes.eval (sources lane) (env lane)
        else no.eval (sources lane) (env lane))
      fun lane active => by
        rw [bit lane m before.2.2, word lane active no before.1, word lane active yes before.2.1]
    simp only [Step.eval, List.append_nil]
    exact this
  | shift op amount value =>
    obtain ⟨beforeAmount, beforeValue⟩ := before
    refine ⟨_, fun _ => rfl, ?_⟩
    let shifted (lane : Fin 64) := op.eval (r.vsrc lane (place.arg amount))
      (r.vsrc64 lane (.vgpr (place.temp + value)))
    let result (lane : Fin 64) := op.eval (amount.eval (sources lane) (env lane))
      ((env lane).words.getD (value + 1) 0 ++ (env lane).words.getD value 0)
    have agree : ∀ lane : Fin 64, r₀.exec[lane] = true → shifted lane = result lane := by
      intro lane active
      have low := holds.word lane active value (by omega)
      have high := holds.word lane active (value + 1) beforeValue
      simp only [shifted, result, Regs.vsrc64, word lane active amount beforeAmount]
      rw [Nat.add_assoc, low, high]
    have first := holds.pushWord same (fun lane => (shifted lane).extractLsb' 0 32)
      (fun lane => (result lane).extractLsb' 0 32) fun lane active => by rw [agree lane active]
    have second := first.pushWord same (fun lane => (shifted lane).extractLsb' 32 32)
      (fun lane => (result lane).extractLsb' 32 32) fun lane active => by rw [agree lane active]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at second
    simp only [Step.eval, List.append_nil, wideWords]
    exact second
  | cmp op a b =>
    refine ⟨_, fun _ => rfl, ?_⟩
    have := holds.pushMask
      (BitVec.ofFnLE fun lane : Fin 64 =>
        r.exec[lane] && op.eval (r.vsrc lane (place.arg a)) (r.vsrc lane (place.arg b)))
      (fun lane => r₀.exec[lane] &&
        op.eval (a.eval (sources lane) (env lane)) (b.eval (sources lane) (env lane)))
      fun lane => by
        rw [getLsbD_ofFnLE, same]
        cases active : r₀.exec[lane]
        · rfl
        · rw [word lane active a before.1, word lane active b before.2]
    simp only [Step.eval, List.append_nil]
    exact this
  | carry subtract a b carryIn =>
    refine ⟨_, fun _ => rfl, ?_⟩
    have flag : ∀ lane, r.carry (carryIn.map place.maskArg) lane =
        carryIn.any (·.eval (predicates lane) (env lane)) := by
      intro lane
      cases carryIn with
      | none => rfl
      | some m => exact bit lane m before.2.2
    let sum (lane : Fin 64) := (if subtract then Ops.subbU32 else Ops.addcU32)
      (r.vsrc lane (place.arg a)) (r.vsrc lane (place.arg b))
      (r.carry (carryIn.map place.maskArg) lane)
    let result (lane : Fin 64) := (if subtract then Ops.subbU32 else Ops.addcU32)
      (a.eval (sources lane) (env lane)) (b.eval (sources lane) (env lane))
      (carryIn.any (·.eval (predicates lane) (env lane)))
    have agree : ∀ lane : Fin 64, r₀.exec[lane] = true → sum lane = result lane := by
      intro lane active
      simp only [sum, result]
      rw [word lane active a before.1, word lane active b before.2.1, flag lane]
    have first := holds.pushWord same (fun lane => (sum lane).1) (fun lane => (result lane).1)
      fun lane active => by rw [agree lane active]
    have second := first.pushMask
      (BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && (sum lane).2)
      (fun lane => r₀.exec[lane] && (result lane).2) fun lane => by
        rw [getLsbD_ofFnLE, same]
        cases active : r₀.exec[lane]
        · rfl
        · rw [agree lane active]
    exact second
  | mask op a b =>
    refine ⟨_, fun _ => rfl, ?_⟩
    rw [setAll_append]
    refine Holds.scc ?_ _
    have := holds.pushMask (op.eval (r.pair (place.maskArg a)) (r.pair (place.maskArg b)))
      (fun lane => maskOp op (a.eval (predicates lane) (env lane)) (b.eval (predicates lane) (env lane)))
      fun lane => by
        rw [← bit lane a before.1, ← bit lane b before.2]
        cases op <;>
          simp only [SOp64.eval, Ops.sXorB64, maskOp, Regs.mask, BitVec.getLsbD_or,
            BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_xor, lane.isLt, decide_true,
            Bool.true_and]
    simp only [Step.eval, List.append_nil]
    exact this
  | maskAnd a b =>
    refine ⟨_, fun _ => rfl, ?_⟩
    rw [setAll_append]
    refine Holds.scc ?_ _
    have := holds.pushMask (r.pair (place.maskArg a) &&& r.pair (place.maskArg b))
      (fun lane => a.eval (predicates lane) (env lane) && b.eval (predicates lane) (env lane))
      fun lane => by
        rw [← bit lane a before.1, ← bit lane b before.2, BitVec.getLsbD_and]
        rfl
    simp only [Step.eval, List.append_nil]
    exact this

theorem Holds.steps (clear : Clear place wordTotal maskTotal) (steps : List Step) :
    ∀ {r : Regs} {env : Fin 64 → Env} {words masks : Nat}, Holds place r₀ r env words masks →
      words + (steps.map Step.words).sum ≤ wordTotal → masks + (steps.map Step.masks).sum ≤ maskTotal →
      Ordered place.predicates.length words masks steps →
      ∃ r', Run (place.emitAll words masks steps) r r' ∧
        Holds place r₀ r' (fun lane => evalSteps (place.sources.map (r₀.vsrc lane))
            (place.predicates.map (r₀.mask · lane)) r₀.exec[lane] (env lane) steps)
          (words + (steps.map Step.words).sum) (masks + (steps.map Step.masks).sum) := by
  induction steps with
  | nil => exact fun holds _ _ _ => ⟨_, .nil _, holds⟩
  | cons step rest ih =>
    intro r env words masks holds fewWords fewMasks ordered
    simp only [List.map_cons, List.sum_cons] at fewWords fewMasks
    obtain ⟨writes, effect, next⟩ := holds.step clear step (by omega) (by omega) ordered.1
    obtain ⟨r', run, final⟩ := ih next (by omega) (by omega) ordered.2
    refine ⟨r', .cons effect run, ?_⟩
    simp only [List.map_cons, List.sum_cons, ← Nat.add_assoc]
    exact final

end Steps

theorem writeWords_eq (place : Placement) (dst : Nat) (words : List Arg) :
    place.writeWords dst words = movWords dst (words.map place.arg) := by
  induction words generalizing dst with
  | nil => rfl
  | cons word rest ih => simp [Placement.writeWords, movWords, ih]

/-- What the instructions that write the result predicates do. -/
theorem writeMasks_run (place : Placement) (scratch : Nat) (free : scratch + 1 < execReg)
    (entries : List (Nat × Nat)) :
    ∀ r : Regs, (∀ entry ∈ entries, entry.1 + 1 < execReg ∧
        (entry.1 + 1 < scratch ∨ scratch + 1 < entry.1) ∧
        place.maskTemp + 2 * entry.2 + 1 < scratch) →
      (∀ entry ∈ entries, ∀ other ∈ entries, entry.1 + 1 < place.maskTemp + 2 * other.2 ∨
        place.maskTemp + 2 * other.2 + 1 < entry.1) →
      (entries.map Prod.fst).Pairwise (fun a b => a + 1 < b ∨ b + 1 < a) →
      ∃ r', Run (place.writeMasks scratch entries) r r' ∧ r'.vgpr = r.vgpr ∧
        (∀ entry ∈ entries, ∀ lane : Fin 64, r'.mask entry.1 lane =
          if r.exec[lane] then r.mask (place.maskTemp + 2 * entry.2) lane else r.mask entry.1 lane) ∧
        ∀ index : Nat, index ≠ scratch → index ≠ scratch + 1 →
          (∀ entry ∈ entries, index ≠ entry.1 ∧ index ≠ entry.1 + 1) → r'.sgpr index = r.sgpr index := by
  induction entries with
  | nil => exact fun r _ _ _ => ⟨r, .nil r, rfl, by simp, fun _ _ _ _ => rfl⟩
  | cons entry rest ih =>
    intro r bounds sources apart
    obtain ⟨dst, mask⟩ := entry
    obtain ⟨low, away, under⟩ := bounds _ List.mem_cons_self
    have separate := sources _ List.mem_cons_self _ List.mem_cons_self
    simp only at low away under separate
    -- The registers after each of the three instructions.
    -- The pairs after a write, without unfolding the writes.
    have written : ∀ (r : Regs) (first : Nat) (value : BitVec 64),
        ((r.setAll (writeS64 first value)).set (.scc (value != 0))).pair first = value :=
      fun r first value => pair_setAll_writeS64 r first value
    let taken := r.pair (place.maskTemp + 2 * mask) &&& r.pair execReg
    let r₁ := (r.setAll (writeS64 scratch taken)).set (.scc (taken != 0))
    have pair₁ : ∀ first : Nat, first + 1 < scratch ∨ scratch + 1 < first → r₁.pair first = r.pair first := by
      intro first outside
      have a := sgpr_writeS64 r scratch first taken (by omega) (by omega)
      have b := sgpr_writeS64 r scratch (first + 1) taken (by omega) (by omega)
      simp only [Regs.pair, r₁, sgpr_set_scc, a, b]
    let kept := r₁.pair dst &&& ~~~r₁.pair execReg
    let r₂ := (r₁.setAll (writeS64 dst kept)).set (.scc (kept != 0))
    have scratch₂ : r₂.pair scratch = taken := by
      have a := sgpr_writeS64 r₁ dst scratch kept (by omega) (by omega)
      have b := sgpr_writeS64 r₁ dst (scratch + 1) kept (by omega) (by omega)
      have : r₁.pair scratch = taken := written r scratch taken
      simpa only [Regs.pair, r₂, sgpr_set_scc, a, b] using this
    have dst₂ : r₂.pair dst = kept := written r₁ dst kept
    let joined := r₂.pair dst ||| r₂.pair scratch
    let r₃ := (r₂.setAll (writeS64 dst joined)).set (.scc (joined != 0))
    have run : Run (Placement.writeMask scratch dst (place.maskTemp + 2 * mask)) r r₃ :=
      .cons (fun _ => rfl) (.cons (fun _ => rfl) (.cons (fun _ => rfl) (.nil _)))
    have sgpr₃ : ∀ index : Nat, index ≠ scratch → index ≠ scratch + 1 → index ≠ dst → index ≠ dst + 1 →
        r₃.sgpr index = r.sgpr index := by
      intro index a b c d
      simp only [r₃, r₂, r₁, sgpr_set_scc, sgpr_writeS64 _ _ _ _ c d, sgpr_writeS64 _ _ _ _ a b]
    have exec₃ : r₃.exec = r.exec :=
      exec_eq _ _ (sgpr₃ _ (by omega) (by omega) (by omega) (by omega))
        (sgpr₃ _ (by omega) (by omega) (by omega) (by omega))
    have mask₃ : ∀ lane : Fin 64, r₃.mask dst lane =
        if r.exec[lane] then r.mask (place.maskTemp + 2 * mask) lane else r.mask dst lane := by
      intro lane
      have value : r₃.pair dst = kept ||| taken := by
        have : r₃.pair dst = joined := written r₂ dst joined
        rw [this]
        simp only [joined, dst₂, scratch₂]
      rw [exec_mask]
      simp only [Regs.mask, value, kept, taken, pair₁ dst (by omega), pair₁ execReg (by omega),
        BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, lane.isLt, decide_true,
        Bool.true_and]
      by_cases active : (r.pair execReg).getLsbD lane = true <;> simp only [active] <;> simp
    simp only [List.map_cons, List.pairwise_cons] at apart
    obtain ⟨r', rest', vgpr, results, kept'⟩ := ih r₃
      (fun entry member => bounds entry (List.mem_cons_of_mem _ member))
      (fun entry member other member' => sources entry (List.mem_cons_of_mem _ member) other
        (List.mem_cons_of_mem _ member')) apart.2
    have separateRest : ∀ entry ∈ rest, dst + 1 < entry.1 ∨ entry.1 + 1 < dst := fun entry member =>
      apart.1 _ (List.mem_map_of_mem member)
    refine ⟨r', run.append rest', vgpr.trans rfl, ?_, ?_⟩
    · intro entry member lane
      rcases List.mem_cons.mp member with rfl | member
      · rw [mask_eq r₃ r' dst lane
          (kept' _ (by omega) (by omega) fun entry member => by
            have := separateRest entry member; omega)
          (kept' _ (by omega) (by omega) fun entry member => by
            have := separateRest entry member; omega)]
        exact mask₃ lane
      · have away' := separateRest entry member
        obtain ⟨_, clear, under'⟩ := bounds entry (List.mem_cons_of_mem _ member)
        have other := sources _ List.mem_cons_self entry (List.mem_cons_of_mem _ member)
        simp only at other
        rw [results entry member lane, exec₃,
          mask_eq r r₃ entry.1 lane (sgpr₃ _ (by omega) (by omega) (by omega) (by omega))
            (sgpr₃ _ (by omega) (by omega) (by omega) (by omega)),
          mask_eq r r₃ (place.maskTemp + 2 * entry.2) lane
            (sgpr₃ _ (by omega) (by omega) (by omega) (by omega))
            (sgpr₃ _ (by omega) (by omega) (by omega) (by omega))]
    · intro index a b outside
      have here := outside _ List.mem_cons_self
      rw [kept' index a b fun entry member => outside entry (List.mem_cons_of_mem _ member),
        sgpr₃ index a b here.1 here.2]

/-- Result words are temporaries or constants, and result masks are temporaries. -/
def Code.Closed (code : Code) (predicates : Nat) : Prop :=
  Ordered predicates 0 0 code.steps ∧
  (∀ word ∈ code.words, match word with | .tmp index => index < code.temps | .lit _ => True | .src _ => False) ∧
  ∀ mask ∈ code.masks, mask < code.maskTemps

instance (code : Code) (predicates : Nat) : Decidable (code.Closed predicates) := by
  have : ∀ word : Arg, Decidable
      (match word with | .tmp index => index < code.temps | .lit _ => True | .src _ => False) := by
    intro word
    cases word <;> infer_instance
  unfold Code.Closed
  infer_instance

instance (code : Code) : Decidable code.Allocatable := by
  unfold Code.Allocatable
  infer_instance

/-- A code implements a PTX instruction if its evaluation gives the result in every lane. -/
theorem implements {code : Code} {inputs outputs : List RegWidth} {predicates : Nat}
    {result : List Nat → List Bool → Option (List Nat × List Bool)} (closed : code.Closed predicates)
    (size : code.words.length = regCount outputs) (small : code.Allocatable)
    (correct : ∀ (sources : List Word) (bits : List Bool), sources.length = regCount inputs →
      bits.length = predicates → ∀ expected, result (values inputs sources) bits = some expected →
      values outputs (code.eval sources bits).1 = expected.1 ∧ (code.eval sources bits).2 = expected.2) :
    Implements code inputs predicates outputs result := by
  refine ⟨size, small, fun place r fits sourceCount predicateCount maskCount => ?_⟩
  obtain ⟨ordered, wordsClosed, masksClosed⟩ := closed
  have clear : Clear place code.temps code.maskTemps :=
    ⟨fits.source, fun index member => (fits.scalar index member).imp_right (by omega),
      fun low member => (fits.predicate low member).imp_right (by omega),
      by have := fits.exec; omega⟩
  have start : Holds place r r (fun _ => {}) 0 0 :=
    ⟨by simp, by simp, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, by simp, by simp⟩
  obtain ⟨r₁, run₁, holds⟩ := start.steps clear code.steps (by simp [Code.temps])
    (by simp [Code.maskTemps]) (by rw [predicateCount]; exact ordered)
  simp only [Nat.zero_add] at holds
  change Holds place r r₁ _ code.temps code.maskTemps at holds
  have same := holds.exec clear (Nat.le_refl _)
  have result := fits.result
  -- The moves into the destination.
  obtain ⟨r₂, run₂, moved, ⟨vkeep₂, skeep₂⟩, _⟩ :=
    mov_expected place.dst (code.words.map place.arg) r₁ (by
      intro position index found
      simp only [List.getElem?_map, Option.map_eq_some_iff] at found
      obtain ⟨word, found, register⟩ := found
      have member := List.mem_of_getElem? found
      have closed := wordsClosed word member
      have bound : position < code.words.length := (List.getElem?_eq_some_iff.mp found).1
      cases word with
      | tmp k =>
        simp only [Placement.arg, VSrc.vgpr.injEq] at register
        have register : (place.temp + k : Nat) = index := register
        have : k < code.temps := closed
        omega
      | lit value => simp [Placement.arg] at register
      | src k => exact closed.elim)
  rw [← writeWords_eq] at run₂
  simp only [List.length_map] at vkeep₂
  have same₂ : r₂.sgpr = r₁.sgpr := funext fun index => skeep₂ index (by simp)
  have exec₂ : r₂.exec = r.exec := (exec_eq _ _ (by rw [same₂]) (by rw [same₂])).trans same
  have limit := fits.exec
  -- The result predicates.
  have entry : ∀ e ∈ place.masks.zip code.masks, e.1 ∈ place.masks ∧ e.2 ∈ code.masks := fun e member =>
    List.of_mem_zip (a := e.1) (b := e.2) member
  obtain ⟨r₃, run₃, vgpr₃, written, skeep₃⟩ := writeMasks_run place
    (place.maskTemp + 2 * code.maskTemps) (by omega) (place.masks.zip code.masks) r₂
    (fun e member => by
      obtain ⟨first, second⟩ := entry e member
      have := fits.masks _ first
      have := masksClosed _ second
      omega)
    (fun e member other member' => by
      have := fits.masks _ (entry e member).1
      have := masksClosed _ (entry other member').2
      omega)
    (by rw [List.map_fst_zip (by omega)]; exact fits.apart)
  refine ⟨r₃, fun lane => (code.eval (place.sources.map (r.vsrc lane))
      (place.predicates.map (r.mask · lane))).1, fun lane => (code.eval
      (place.sources.map (r.vsrc lane)) (place.predicates.map (r.mask · lane))).2,
    (run₁.append run₂).append run₃, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun lane expected => correct _ _ (by simpa using sourceCount) (by simpa using predicateCount) expected
  · intro index bound lane
    have found : (code.words.map place.arg)[index]? = some (place.arg code.words[index]) := by
      simp [bound]
    have value := moved index _ found lane
    rw [vgpr₃, value, same]
    cases active : r.exec[lane]
    · have := holds.idle lane active (place.dst + index)
      simpa using this
    · have closed := wordsClosed _ (List.getElem_mem bound)
      have read : r₁.vsrc lane (place.arg code.words[index]) =
          code.words[index].eval (place.sources.map (r.vsrc lane))
            (evalSteps (place.sources.map (r.vsrc lane)) (place.predicates.map (r.mask · lane))
              true {} code.steps) := by
        have := holds.arg clear (Nat.le_refl _) (Nat.le_refl _) lane active code.words[index] (by
          cases word : code.words[index] with
          | tmp k => rw [word] at closed; exact closed
          | _ => trivial)
        rw [active] at this
        exact this
      simp only [ite_true, read, Code.eval]
      simp [List.getD_eq_getElem?_getD, bound]
  · intro index low found lane
    have bound : index < place.masks.length := (List.getElem?_eq_some_iff.mp found).1
    have bound' : index < code.masks.length := maskCount ▸ bound
    have value : place.masks[index] = low := (List.getElem?_eq_some_iff.mp found).2
    have member : (low, code.masks[index]) ∈ place.masks.zip code.masks := by
      rw [← value, List.mem_iff_getElem]
      exact ⟨index, by simp [bound, bound'], by simp⟩
    have closed := masksClosed _ (List.getElem_mem bound')
    have away := (fits.masks low (List.mem_of_getElem? found)).2
    rw [written _ member lane, exec₂,
      mask_eq r₁ r₂ _ lane (by rw [same₂]) (by rw [same₂]),
      mask_eq r₁ r₂ low lane (by rw [same₂]) (by rw [same₂]),
      holds.mask lane _ closed,
      mask_eq r r₁ low lane (holds.skeep _ (by omega)) (holds.skeep _ (by omega))]
    cases active : r.exec[lane]
    · rfl
    · simp [Code.eval, List.getD_eq_getElem?_getD, bound']
  · intro index outside
    simp only [Placement.vregs, List.mem_append, List.mem_map, List.mem_range, not_or, not_exists,
      not_and] at outside
    rw [vgpr₃, vkeep₂ index (by simpa using outside.1)]
    refine holds.vkeep index ?_
    by_contra inside
    exact outside.2 (index - place.temp) (by omega) (by omega)
  · intro index outside
    simp only [Placement.sregs, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false, List.mem_map, List.mem_range, not_or, not_exists, not_and] at outside
    have clear' : index < place.maskTemp ∨ place.maskTemp + 2 * code.maskTemps + 2 ≤ index := by
      by_contra inside
      exact outside.2 (index - place.maskTemp) (by omega) (by omega)
    rw [skeep₃ index (by omega) (by omega) fun e member => outside.1 e.1 (entry e member).1, same₂]
    exact holds.skeep index (by omega)

end AMDGPU.Lowering.Rows
