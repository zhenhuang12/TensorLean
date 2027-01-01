import AMDGPU.Lowering.Instr.GroupAddress

/-! The vector code of `wgmma` in one lane: addresses, conversions and the parts of bytes. -/

namespace AMDGPU.Lowering.Rows

/-! ### Instructions on vector registers and constants -/

def LaneView.read (view : LaneView) : VSrc → Word
  | .vgpr index => view.word index
  | .scalar (.lit value) => value
  | .scalar (.reg _) => 0

def PlainSource : VSrc → Prop
  | .scalar (.reg _) => False
  | _ => True

/-- What an instruction does in a lane. -/
def laneStep (instr : Instr) : LaneStep :=
  match instr with
  | .vop1 op dst a => .one instr dst fun view => op.eval (view.read a)
  | .vop2 op dst a b => .one instr dst fun view => op.eval (view.read a) (view.read b)
  | .vop3 op dst a b c => .one instr dst fun view => op.eval (view.read a) (view.read b) (view.read c)
  | .vcndmask dst a b mask => .one instr dst fun view => if view.bit mask then view.read b else view.read a
  | .vcmp op low a b => .flag instr low fun view => op.eval (view.read a) (view.read b)
  | .fop1 target op dst a => .one instr dst fun view => op.eval target (view.read a.source)
  | _ => .one instr 0 fun _ => 0

/-- The instructions that `laneStep` knows, with masks in `flag`. -/
def PlainInstr (flag : Nat) : Instr → Prop
  | .vop1 _ _ a => PlainSource a
  | .vop2 _ _ a b => PlainSource a ∧ PlainSource b
  | .vop3 _ _ a b c => PlainSource a ∧ PlainSource b ∧ PlainSource c
  | .vcndmask _ a b mask => PlainSource a ∧ PlainSource b ∧ mask = flag
  | .vcmp _ low a b => PlainSource a ∧ PlainSource b ∧ low = flag
  | .fop1 _ _ _ a => PlainSource a.source ∧ a.negative = false
  | _ => False

theorem read_view (r : Regs) (flags : List Nat) (lane : Fin 64) (source : VSrc) (plain : PlainSource source) :
    r.vsrc lane source = (viewOf r flags lane).read source := by
  match source, plain with
  | .vgpr _, _ => rfl
  | .scalar (.lit _), _ => rfl

theorem plain_valid (flag : Nat) (instr : Instr) (plain : PlainInstr flag instr) :
    (laneStep instr).instr = instr ∧ (laneStep instr).Valid [flag] ∧ ∀ low ∈ (laneStep instr).pairs, low ∈ [flag] := by
  cases instr with
  | vop1 op dst a =>
    refine ⟨rfl, fun r next => ?_, fun _ member => absurd member List.not_mem_nil⟩
    have value : ∀ lane, r.vsrc lane a = (viewOf r [flag] lane).read a := fun lane => read_view r _ lane a plain
    simp only [laneStep, LaneStep.instr, Instr.effect, ← value]
  | vop2 op dst a b =>
    refine ⟨rfl, fun r next => ?_, fun _ member => absurd member List.not_mem_nil⟩
    have first : ∀ lane, r.vsrc lane a = (viewOf r [flag] lane).read a := fun lane => read_view r _ lane a plain.1
    have second : ∀ lane, r.vsrc lane b = (viewOf r [flag] lane).read b := fun lane => read_view r _ lane b plain.2
    simp only [laneStep, LaneStep.instr, Instr.effect, ← first, ← second]
  | vop3 op dst a b c =>
    refine ⟨rfl, fun r next => ?_, fun _ member => absurd member List.not_mem_nil⟩
    have first : ∀ lane, r.vsrc lane a = (viewOf r [flag] lane).read a := fun lane => read_view r _ lane a plain.1
    have second : ∀ lane, r.vsrc lane b = (viewOf r [flag] lane).read b := fun lane => read_view r _ lane b plain.2.1
    have third : ∀ lane, r.vsrc lane c = (viewOf r [flag] lane).read c := fun lane => read_view r _ lane c plain.2.2
    simp only [laneStep, LaneStep.instr, Instr.effect, ← first, ← second, ← third]
  | vcndmask dst a b mask =>
    obtain ⟨plainA, plainB, rfl⟩ := plain
    refine ⟨rfl, fun r next => ?_, fun _ member => absurd member List.not_mem_nil⟩
    have first : ∀ lane, r.vsrc lane a = (viewOf r [mask] lane).read a := fun lane => read_view r _ lane a plainA
    have second : ∀ lane, r.vsrc lane b = (viewOf r [mask] lane).read b := fun lane => read_view r _ lane b plainB
    have bit : ∀ lane : Fin 64, (viewOf r [mask] lane).bit mask = r.mask mask lane := fun lane => by simp [viewOf]
    simp only [laneStep, LaneStep.instr, Instr.effect, ← first, ← second, bit]
    rfl
  | vcmp op low a b =>
    obtain ⟨plainA, plainB, rfl⟩ := plain
    refine ⟨rfl, fun r next => ?_, fun _ member => member⟩
    have first : ∀ lane, r.vsrc lane a = (viewOf r [low] lane).read a := fun lane => read_view r _ lane a plainA
    have second : ∀ lane, r.vsrc lane b = (viewOf r [low] lane).read b := fun lane => read_view r _ lane b plainB
    simp only [laneStep, LaneStep.instr, Instr.effect, ← first, ← second]
  | fop1 target op dst a =>
    obtain ⟨source, negative⟩ := a
    obtain ⟨plain, positive⟩ := plain
    change negative = false at positive
    subst positive
    refine ⟨rfl, fun r next => ?_, fun _ member => absurd member List.not_mem_nil⟩
    have value : ∀ lane, r.fsrc target lane ⟨source, false⟩ = (viewOf r [flag] lane).read source := fun lane =>
      read_view r _ lane source plain
    simp only [laneStep, LaneStep.instr, Instr.effect, value]
  | _ => exact plain.elim

/-- The registers of a lane after code of such instructions. -/
def laneAfter (code : List Instr) (view : LaneView) : LaneView := runLanes (code.map laneStep) view

theorem plain_run (flag : Nat) (low : flag + 1 < execReg) (code : List Instr) (plain : ∀ instr ∈ code, PlainInstr flag instr)
    (r : Regs) : ∃ r', Run code r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → viewOf r' [flag] lane = laneAfter code (viewOf r [flag] lane)) ∧
      Keeps r r' ((code.map laneStep).flatMap LaneStep.words) [flag, flag + 1] := by
  obtain ⟨r', run, on, -, keeps⟩ := lanes_run [flag] ⟨by simpa using low, by simp⟩ (code.map laneStep) (fun step member => by
    obtain ⟨instr, inside, rfl⟩ := List.mem_map.mp member
    exact (plain_valid flag instr (plain instr inside)).2) r
  have same : (code.map laneStep).map LaneStep.instr = code := by
    rw [List.map_map]
    exact (List.map_congr_left fun instr inside => (plain_valid flag instr (plain instr inside)).1).trans (List.map_id _)
  rw [same] at run
  refine ⟨r', run, on, keeps.mono (List.Subset.refl _) fun index member => ?_⟩
  simp only [List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member ⊢
  obtain ⟨pair, ⟨step, ⟨instr, inside, rfl⟩, here⟩, which⟩ := member
  have := (plain_valid flag instr (plain instr inside)).2.2 pair here
  rw [List.mem_singleton] at this
  exact this ▸ which

theorem laneAfter_append (first second : List Instr) (view : LaneView) :
    laneAfter (first ++ second) view = laneAfter second (laneAfter first view) := by
  simp [laneAfter, runLanes]

theorem laneAfter_keeps (code : List Instr) (view : LaneView) (index : Nat)
    (away : index ∉ (code.map laneStep).flatMap LaneStep.words) : (laneAfter code view).word index = view.word index := by
  induction code generalizing view with
  | nil => rfl
  | cons instr code step =>
    simp only [List.map_cons, List.flatMap_cons, List.mem_append, not_or] at away
    refine (step _ away.2).trans ?_
    have first := away.1
    cases instr <;> first
      | rfl
      | (simp only [laneStep, LaneStep.words, List.mem_singleton] at first
         simp [laneStep, LaneStep.apply, first])

namespace GroupProduct

variable (p : GroupProduct)

theorem equal_zero (word : Word) : ((VCmp.u32 .eq).eval (0#32) word = true) = (word = 0) := by
  change (((0 : Word) == word) = true) = _
  rw [beq_iff_eq]
  exact propext eq_comm

theorem literal_plain (value : Nat) : PlainSource (literal value) := trivial

theorem address_plain (kMajor : Bool) (size base from' low : Nat) :
    ∀ instr ∈ p.addressCode kMajor size base from' low, PlainInstr p.flag instr := by
  cases kMajor <;> simp [addressCode, PlainInstr, PlainSource, literal]

theorem address_words (kMajor : Bool) (size base from' low : Nat) :
    ∀ index ∈ ((p.addressCode kMajor size base from' low).map laneStep).flatMap LaneStep.words, p.v < index ∧ index < p.v + 9 := by
  cases kMajor <;> simp [addressCode, laneStep, LaneStep.words]

/-- The values of both index registers, before the distances are added up. -/
theorem address_eval (kMajor : Bool) (size base from' low : Nat) (view : LaneView) (away : low < p.v ∨ p.v + 9 ≤ low)
    (away' : low + 1 < p.v ∨ p.v + 9 ≤ low + 1) :
    (laneAfter (p.addressCode kMajor size base from' low) view).word p.place =
      let mn := BitVec.ofNat 32 base + (15 &&& view.word p.v)
      let k := BitVec.ofNat 32 from' + view.word p.v >>> 4 * BitVec.ofNat 32 p.form.perLane
      addressWord kMajor (view.word low) (view.word (low + 1)) (if kMajor then mn else k)
        ((if kMajor then k else mn) * BitVec.ofNat 32 size) := by
  have l (k : Nat) (small : k < 9) : (low = p.v + k) = False := eq_false (by omega)
  cases kMajor <;>
  · simp only [laneAfter, runLanes, addressCode, place, literal, List.map_cons, List.map_append, List.map_nil, List.foldl_cons,
      List.foldl_nil, List.foldl_append, laneStep, LaneStep.apply, LaneView.read, Bool.false_eq_true, ite_true, ite_false,
      Nat.add_left_cancel_iff, Nat.reduceEqDiff, Nat.reduceLT, l]
    simp only [equal_zero]
    rfl

/-- The `k` of a lane. -/
def columnWord (from' : Nat) (lane : Word) : Word := BitVec.ofNat 32 from' + lane >>> 4 * BitVec.ofNat 32 p.form.perLane

theorem convert_plain (type : FactorType) (negate : Bool) (from' : Nat) :
    ∀ instr ∈ p.convertCode type negate from', PlainInstr p.flag instr := by
  cases type <;> cases negate <;> by_cases wide : p.form.format = .f32 <;>
    simp [convertCode, clearCode, halfCode, wideCode, signCode, PlainInstr, PlainSource, literal, wide, FactorType.isInteger]

theorem convert_words (type : FactorType) (negate : Bool) (from' : Nat) :
    ∀ index ∈ ((p.convertCode type negate from').map laneStep).flatMap LaneStep.words, p.v + 1 < index ∧ index < p.v + 6 := by
  cases type <;> cases negate <;> by_cases wide : p.form.format = .f32 <;>
    simp [convertCode, clearCode, halfCode, wideCode, signCode, laneStep, LaneStep.words, wide, FactorType.isInteger, raw]

theorem less_word (a b : Word) : ((VCmp.u32 .lt).eval a b = true) = (a.toNat < b.toNat) := by
  change ((a.ult b) = true) = _
  simp [BitVec.ult]

theorem convert_eval (type : FactorType) (negate : Bool) (from' : Nat) (view : LaneView) (small : p.depth < 2 ^ 32) :
    (laneAfter (p.convertCode type negate from') view).word p.raw =
      p.convert type negate (if (p.columnWord from' (view.word p.v)).toNat < p.depth then view.word p.raw else 0) := by
  have depth : (BitVec.ofNat 32 p.depth).toNat = p.depth := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have cleared : (laneAfter (p.clearCode from') view).word p.raw =
      if (p.columnWord from' (view.word p.v)).toNat < p.depth then view.word p.raw else 0 := by
    simp only [laneAfter, runLanes, clearCode, raw, literal, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, laneStep,
      LaneStep.apply, LaneView.read, ite_true, ite_false, Nat.add_left_cancel_iff, Nat.reduceEqDiff, less_word, depth]
    rfl
  have halved (view : LaneView) : (laneAfter (p.halfCode type) view).word p.raw = match type with
      | .e4m3 => e4m3Half (view.word p.raw)
      | .e5m2 => view.word p.raw <<< 8
      | _ => view.word p.raw := by
    have eight : (BitVec.ofNat 32 8).toNat = 8 := rfl
    cases type <;> first
      | rfl
      | (simp only [laneAfter, runLanes, halfCode, raw, literal, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil,
          laneStep, LaneStep.apply, LaneView.read, ite_true, ite_false, Nat.add_left_cancel_iff, Nat.reduceEqDiff, less_word, eight]
         rfl)
  have widened (view : LaneView) : (laneAfter (p.wideCode type) view).word p.raw = if p.form.format = .f32 then
      match type with
      | .tf32 => view.word p.raw
      | .bf16 => view.word p.raw <<< 16
      | _ => F16.toF32 p.target (view.word p.raw)
    else view.word p.raw := by
    by_cases wide : p.form.format = .f32 <;> cases type <;>
      simp only [laneAfter, runLanes, wideCode, literal, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, laneStep,
        LaneStep.apply, LaneView.read, ite_true, ite_false, wide] <;> rfl
  have signed (view : LaneView) : (laneAfter (p.signCode type negate) view).word p.raw =
      if negate = true ∧ type.isInteger = false then (if p.form.format = .f32 then 0x80000000 else 0x8000) ^^^ view.word p.raw
      else view.word p.raw := by
    unfold signCode
    split_ifs <;>
      simp only [laneAfter, runLanes, literal, List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil, laneStep,
        LaneStep.apply, LaneView.read, ite_true] <;> rfl
  rw [convertCode, laneAfter_append, laneAfter_append, laneAfter_append, signed, widened, halved, cleared]
  cases type <;> rfl

end GroupProduct

end AMDGPU.Lowering.Rows
