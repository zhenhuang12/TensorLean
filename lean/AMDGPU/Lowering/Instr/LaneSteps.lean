import AMDGPU.Lowering.Instr.MixedFma
import AMDGPU.Lowering.Instr.DoubleRows
import AMDGPU.Lowering.Instr.UnaryRowsSpec

/-!
Straight code whose instructions act on each lane by itself. `lanes_run` turns a run of such instructions into the
evaluation of one function for each active lane, so that a proof about the code only has to simplify that function.
-/

namespace AMDGPU.Lowering.Rows

/-- The vector registers of one lane, and its bit in the scalar pairs. -/
structure LaneView where
  word : Nat → Word
  bit : Nat → Bool

/-- What a lane sees. Pairs outside `flags` read as false. -/
def viewOf (r : Regs) (flags : List Nat) (lane : Fin 64) : LaneView where
  word index := (r.vgpr index)[lane]
  bit low := decide (low ∈ flags) && r.mask low lane

/-- An instruction and what it writes in a lane: a register, a register pair, a bit, or a register pair and a bit. -/
inductive LaneStep
  | one (instr : Instr) (dst : Nat) (value : LaneView → Word)
  | two (instr : Instr) (dst : Nat) (value : LaneView → Double)
  | flag (instr : Instr) (low : Nat) (value : LaneView → Bool)
  | both (instr : Instr) (dst low : Nat) (value : LaneView → Double × Bool)

namespace LaneStep

def instr : LaneStep → Instr
  | .one instr _ _ | .two instr _ _ | .flag instr _ _ | .both instr _ _ _ => instr

def words : LaneStep → List Nat
  | .one _ dst _ => [dst]
  | .two _ dst _ | .both _ dst _ _ => [dst, dst + 1]
  | .flag .. => []

def pairs : LaneStep → List Nat
  | .flag _ low _ | .both _ _ low _ => [low]
  | _ => []

def apply (step : LaneStep) (view : LaneView) : LaneView :=
  let pair (dst : Nat) (value : Double) : Nat → Word := fun index =>
    if index = dst + 1 then value.extractLsb' 32 32 else if index = dst then value.extractLsb' 0 32 else view.word index
  match step with
  | .one _ dst value => { view with word := fun index => if index = dst then value view else view.word index }
  | .two _ dst value => { view with word := pair dst (value view) }
  | .flag _ low value => { view with bit := fun index => if index = low then value view else view.bit index }
  | .both _ dst low value =>
    { word := pair dst (value view).1, bit := fun index => if index = low then (value view).2 else view.bit index }

/-- The effect of the instruction is what the step says. -/
def Valid (flags : List Nat) (step : LaneStep) : Prop :=
  ∀ (r : Regs) (next : Nat), step.instr.effect r next = .regs (match step with
    | .one _ dst value => [.v dst r.exec (Vector.ofFn fun lane => value (viewOf r flags lane))]
    | .two _ dst value => [.v dst r.exec (Vector.ofFn fun lane => (value (viewOf r flags lane)).extractLsb' 0 32),
        .v (dst + 1) r.exec (Vector.ofFn fun lane => (value (viewOf r flags lane)).extractLsb' 32 32)]
    | .flag _ low value => writeS64 low (BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && value (viewOf r flags lane))
    | .both _ dst low value => .v dst r.exec (Vector.ofFn fun lane => (value (viewOf r flags lane)).1.extractLsb' 0 32) ::
        .v (dst + 1) r.exec (Vector.ofFn fun lane => (value (viewOf r flags lane)).1.extractLsb' 32 32) ::
        writeS64 low (BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && (value (viewOf r flags lane)).2)) next

end LaneStep

def runLanes (steps : List LaneStep) (view : LaneView) : LaneView := steps.foldl (fun view step => step.apply view) view

/-- What a run of lane steps leaves. -/
def LanesRun (steps : List LaneStep) (flags : List Nat) (r r' : Regs) : Prop :=
  Run (steps.map LaneStep.instr) r r' ∧
  (∀ lane : Fin 64, r.exec[lane] = true → viewOf r' flags lane = runLanes steps (viewOf r flags lane)) ∧
  (∀ lane : Fin 64, r.exec[lane] = false → ∀ index, (r'.vgpr index)[lane] = (r.vgpr index)[lane]) ∧
  Keeps r r' (steps.flatMap LaneStep.words) ((steps.flatMap LaneStep.pairs).flatMap fun low => [low, low + 1])

/-- The pairs in `flags` do not overlap each other or `EXEC`. -/
def Apart (flags : List Nat) : Prop :=
  (∀ low ∈ flags, low + 1 < execReg) ∧ ∀ p ∈ flags, ∀ q ∈ flags, p ≠ q → p + 1 < q ∨ q + 1 < p

/-- One lane of a register after a vector write. -/
theorem lane_set_v (r : Regs) (dst index : Nat) (value : Fin 64 → Word) (lane : Fin 64) :
    ((r.set (.v dst r.exec (Vector.ofFn value))).vgpr index)[lane] =
      if index = dst ∧ r.exec[lane] = true then value lane else (r.vgpr index)[lane] := by
  rw [vgpr_set_v]
  by_cases same : index = dst
  · subst same
    cases on : r.exec[lane] with
    | true => simp [on, show r.exec[lane.val] = true from on]
    | false => simp [on, show r.exec[lane.val] = false from on]
  · simp [same]

/-- The masks in `flags` after a new mask. -/
theorem bit_writeS64 {flags : List Nat} (apart : Apart flags) (r q : Regs) (same : q.sgpr = r.sgpr) (low : Nat)
    (member : low ∈ flags) (bits : Fin 64 → Bool) (lane : Fin 64) (on : r.exec[lane] = true) :
    (viewOf (q.setAll (writeS64 low (BitVec.ofFnLE fun lane : Fin 64 => r.exec[lane] && bits lane))) flags lane).bit =
      fun index => if index = low then bits lane else (viewOf r flags lane).bit index := by
  funext index
  simp only [viewOf]
  by_cases here : index = low
  · subst here
    rw [mask_writeS64, getLsbD_ofFnLE, on]
    simp [member]
  · by_cases other : index ∈ flags
    · have := apart.2 index other low member here
      rw [mask_eq r _ index lane ((sgpr_writeS64 _ _ _ _ (by omega) (by omega)).trans (congrFun same _))
        ((sgpr_writeS64 _ _ _ _ (by omega) (by omega)).trans (congrFun same _))]
      simp [here]
    · simp [here, other]

theorem one_run {instr : Instr} {dst : Nat} {value : LaneView → Word} {flags : List Nat}
    (valid : (LaneStep.one instr dst value).Valid flags) (r : Regs) : ∃ r', LanesRun [.one instr dst value] flags r r' := by
  refine ⟨_, run_single (valid r), fun lane on => ?_, fun lane off index => ?_, fun index outside => ?_, fun _ _ => rfl⟩
  · refine congrArg (fun word => LaneView.mk word _) ?_
    funext index
    refine (lane_set_v r dst index (fun lane => value (viewOf r flags lane)) lane).trans ?_
    simp only [on, and_true]
    rfl
  · simp only [setAll_cons, setAll_nil, lane_set_v, off, Bool.false_eq_true, and_false, ite_false]
  · have other : index ≠ dst := by simpa [LaneStep.words] using outside
    simp only [setAll_cons, setAll_nil, vgpr_set_v, other, ite_false]

theorem pair_lane (r : Regs) (dst index : Nat) (value : Fin 64 → Double) (lane : Fin 64) :
    (((r.set (.v dst r.exec (Vector.ofFn fun lane => (value lane).extractLsb' 0 32))).set
      (.v (dst + 1) r.exec (Vector.ofFn fun lane => (value lane).extractLsb' 32 32))).vgpr index)[lane] =
      if r.exec[lane] = true then
        if index = dst + 1 then (value lane).extractLsb' 32 32 else if index = dst then (value lane).extractLsb' 0 32
        else (r.vgpr index)[lane]
      else (r.vgpr index)[lane] := by
  have step := lane_set_v (r.set (.v dst r.exec (Vector.ofFn fun lane => (value lane).extractLsb' 0 32))) (dst + 1) index
    (fun lane => (value lane).extractLsb' 32 32) lane
  rw [show (r.set (.v dst r.exec (Vector.ofFn fun lane => (value lane).extractLsb' 0 32))).exec = r.exec from rfl] at step
  rw [step, lane_set_v]
  cases r.exec[lane] <;> simp

theorem two_run {instr : Instr} {dst : Nat} {value : LaneView → Double} {flags : List Nat}
    (valid : (LaneStep.two instr dst value).Valid flags) (r : Regs) : ∃ r', LanesRun [.two instr dst value] flags r r' := by
  refine ⟨_, run_single (valid r), fun lane on => ?_, fun lane off index => ?_, fun index outside => ?_, fun _ _ => rfl⟩
  · refine congrArg (fun word => LaneView.mk word _) ?_
    funext index
    refine (pair_lane r dst index (fun lane => value (viewOf r flags lane)) lane).trans ?_
    rw [ite_eq_left on]
    rfl
  · refine (pair_lane r dst index (fun lane => value (viewOf r flags lane)) lane).trans ?_
    rw [ite_eq_right (by simp [off])]
  · have other : index ≠ dst ∧ index ≠ dst + 1 := by simpa [LaneStep.words] using outside
    simp only [setAll_cons, setAll_nil, vgpr_set_v, other.1, other.2, ite_false]

theorem flag_run {instr : Instr} {low : Nat} {value : LaneView → Bool} {flags : List Nat} (apart : Apart flags)
    (member : low ∈ flags) (valid : (LaneStep.flag instr low value).Valid flags) (r : Regs) :
    ∃ r', LanesRun [.flag instr low value] flags r r' := by
  refine ⟨_, run_single (valid r), fun lane on => ?_, fun lane off index => rfl, fun index outside => rfl,
    fun index outside => ?_⟩
  · have bits := bit_writeS64 apart r r rfl low member (fun lane => value (viewOf r flags lane)) lane on
    exact congrArg (LaneView.mk _) bits
  · have other : index ≠ low ∧ index ≠ low + 1 := by simpa [LaneStep.pairs] using outside
    exact sgpr_writeS64 _ _ _ _ other.1 other.2

theorem both_run {instr : Instr} {dst low : Nat} {value : LaneView → Double × Bool} {flags : List Nat}
    (apart : Apart flags) (member : low ∈ flags) (valid : (LaneStep.both instr dst low value).Valid flags) (r : Regs) :
    ∃ r', LanesRun [.both instr dst low value] flags r r' := by
  refine ⟨_, run_single (valid r), fun lane on => ?_, fun lane off index => ?_, fun index outside => ?_,
    fun index outside => ?_⟩
  · simp only [setAll_cons]
    have bits := bit_writeS64 apart r ((r.set (.v dst r.exec (Vector.ofFn fun lane =>
        (value (viewOf r flags lane)).1.extractLsb' 0 32))).set (.v (dst + 1) r.exec (Vector.ofFn fun lane =>
        (value (viewOf r flags lane)).1.extractLsb' 32 32))) rfl low member
      (fun lane => (value (viewOf r flags lane)).2) lane on
    refine (congrArg (LaneView.mk _) bits).trans ?_
    refine congrArg (fun word => LaneView.mk word _) ?_
    funext index
    refine (pair_lane r dst index (fun lane => (value (viewOf r flags lane)).1) lane).trans ?_
    rw [ite_eq_left on]
    rfl
  · simp only [setAll_cons]
    refine (pair_lane r dst index (fun lane => (value (viewOf r flags lane)).1) lane).trans ?_
    rw [ite_eq_right (by simp [off])]
  · have other : index ≠ dst ∧ index ≠ dst + 1 := by simpa [LaneStep.words] using outside
    simp only [setAll_cons, writeS64, setAll_nil, vgpr_set_s, vgpr_set_v, other.1, other.2, ite_false]
  · have other : index ≠ low ∧ index ≠ low + 1 := by simpa [LaneStep.pairs] using outside
    simp only [setAll_cons]
    exact sgpr_writeS64 _ _ _ _ other.1 other.2

theorem step_run {step : LaneStep} {flags : List Nat} (valid : step.Valid flags) (apart : Apart flags)
    (known : ∀ low ∈ step.pairs, low ∈ flags) (r : Regs) : ∃ r', LanesRun [step] flags r r' :=
  match step with
  | .one .. => one_run valid r
  | .two .. => two_run valid r
  | .flag _ low _ => flag_run apart (known low List.mem_cons_self) valid r
  | .both _ _ low _ => both_run apart (known low List.mem_cons_self) valid r

theorem lanes_run (flags : List Nat) (apart : Apart flags) (steps : List LaneStep)
    (valid : ∀ step ∈ steps, step.Valid flags ∧ ∀ low ∈ step.pairs, low ∈ flags) (r : Regs) :
    ∃ r', LanesRun steps flags r r' := by
  induction steps generalizing r with
  | nil => exact ⟨r, .nil _, fun _ _ => rfl, fun _ _ _ => rfl, .refl r⟩
  | cons step rest induct =>
    obtain ⟨here, known⟩ := valid step List.mem_cons_self
    obtain ⟨r₁, run₁, on₁, off₁, keeps₁⟩ := step_run here apart known r
    obtain ⟨r₂, run₂, on₂, off₂, keeps₂⟩ := induct (fun other member => valid other (List.mem_cons_of_mem _ member)) r₁
    have same : r₁.exec = r.exec := keeps₁.sameExec fun index member => by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
        or_false] at member
      obtain ⟨low, inside, h | h⟩ := member <;> have := apart.1 low (known low inside) <;> omega
    refine ⟨r₂, run₁.append run₂, fun lane on => ?_, fun lane off index => ?_, ?_⟩
    · rw [on₂ lane (by rw [same]; exact on), on₁ lane on]
      rfl
    · rw [off₂ lane (by rw [same]; exact off), off₁ lane off]
    · have both := keeps₁.append keeps₂
      simpa only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append] using both

/-- The register pair of a lane. -/
def LaneView.pair (view : LaneView) (low : Nat) : Double := view.word (low + 1) ++ view.word low

theorem LanesRun.exec {steps : List LaneStep} {flags : List Nat} {r r' : Regs} (run : LanesRun steps flags r r')
    (apart : Apart flags) (known : ∀ step ∈ steps, ∀ low ∈ step.pairs, low ∈ flags) : r'.exec = r.exec :=
  run.2.2.2.sameExec fun index member => by
    simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨low, ⟨step, inside, here⟩, h | h⟩ := member <;> have := apart.1 low (known step inside low here) <;> omega

/-- A register after the run, as the statements of the rows give it. -/
theorem LanesRun.writes {steps : List LaneStep} {flags : List Nat} {r r' : Regs} (run : LanesRun steps flags r r') (dst : Nat) :
    Writes r r' dst fun lane => (runLanes steps (viewOf r flags lane)).word dst := fun lane => by
  cases on : r.exec[lane] with
  | true => exact congrFun (congrArg LaneView.word (run.2.1 lane on)) dst
  | false => exact run.2.2.1 lane on dst

/-! ### Pairs of registers in evaluated steps -/

theorem pair_two (dst : Nat) (value : Double) (word : Nat → Word) :
    let after : Nat → Word := fun index =>
      if index = dst + 1 then value.extractLsb' 32 32 else if index = dst then value.extractLsb' 0 32 else word index
    after (dst + 1) ++ after dst = value := by
  simp [pair_code]

theorem pair_parts (high low : Word) :
    (high ++ low : Double).extractLsb' 0 32 = low ∧ (high ++ low : Double).extractLsb' 32 32 = high := by
  constructor <;>
  · apply BitVec.eq_of_getLsbD_eq
    intro i inside
    rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append]
    simp [inside]

/-- A register pair after a run without masks. -/
theorem LanesRun.double {steps : List LaneStep} {r r' : Regs} {dst : Nat} {temps : List Nat}
    {result : Fin 64 → Double → Prop} (run : LanesRun steps [] r r') (pairs : steps.flatMap LaneStep.pairs = [])
    (words : steps.flatMap LaneStep.words ⊆ dst :: (dst + 1) :: temps)
    (correct : ∀ lane, result lane ((runLanes steps (viewOf r [] lane)).pair dst)) :
    DoubleResult (steps.map LaneStep.instr) r dst temps result := by
  refine ⟨r', fun lane => (runLanes steps (viewOf r [] lane)).pair dst, run.1, fun lane => ?_, fun lane => ?_, correct,
    run.2.2.2.mono words (by simp [pairs])⟩
  · refine (run.writes dst lane).trans ?_
    simp only [LaneView.pair, (pair_parts _ _).1]
  · refine (run.writes (dst + 1) lane).trans ?_
    simp only [LaneView.pair, (pair_parts _ _).2]

/-- A register after a run without masks. -/
theorem LanesRun.typed {steps : List LaneStep} {r r' : Regs} {dst : Nat} {temps : List Nat}
    {result : Fin 64 → Word → Prop} (run : LanesRun steps [] r r') (pairs : steps.flatMap LaneStep.pairs = [])
    (words : steps.flatMap LaneStep.words ⊆ dst :: temps)
    (correct : ∀ lane, result lane ((runLanes steps (viewOf r [] lane)).word dst)) :
    TypedResult (steps.map LaneStep.instr) r dst temps [] result :=
  ⟨r', _, run.1, run.writes dst, fun lane _ => correct lane, run.2.2.2.mono words (by simp [pairs])⟩

/-- Without masks nothing can overlap. -/
theorem lanes_plain (steps : List LaneStep) (valid : ∀ step ∈ steps, step.Valid []) (pairs : steps.flatMap LaneStep.pairs = [])
    (r : Regs) : ∃ r', LanesRun steps [] r r' :=
  lanes_run [] ⟨by simp, by simp⟩ steps (fun step member => ⟨valid step member, fun low inside => by
    have : low ∈ steps.flatMap LaneStep.pairs := List.mem_flatMap.mpr ⟨step, member, inside⟩
    rw [pairs] at this
    exact this⟩) r

end AMDGPU.Lowering.Rows
