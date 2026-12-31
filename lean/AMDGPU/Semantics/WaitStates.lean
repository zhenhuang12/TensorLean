import AMDGPU.Semantics.Wave

/-!
Dependencies the hardware does not check, for the instructions modeled here: section 4.5, table 11,
and the matrix dependencies in section 7.5 of the CDNA3 and section 7.6 of the CDNA4 manual. A
program that breaks one may read a stale register, so its execution is outside the machine model
and the check must hold before the model applies.
-/

namespace AMDGPU.Instr

def isMfma : Instr → Bool
  | .mfma .. => true
  | _ => false

/-- Vector ALU instructions, which include lane moves and matrix products. -/
def isValu : Instr → Bool
  | .readfirstlane .. | .readlane .. | .writelane .. | .vop1 .. | .vop2 .. | .vop3 .. | .fop2 ..
  | .fop1 .. | .fclamp2 .. | .fclamp3 .. | .fop3 .. | .vcmpGtI32 .. | .vcmp .. | .vcndmask .. | .movDpp .. | .addDpp .. | .pk2 ..
  | .pkFma .. | .pkSel2 .. | .pkSelFma .. | .pkMov .. | .approx .. | .divScale .. | .divFmas ..
  | .divFixup .. | .madU64 .. | .madI64 .. | .mbcnt .. | .addCarry .. | .shift64 ..
  | .permlane32Swap .. | .mfma .. => true
  | _ => false

def isTrans : Instr → Bool
  | .approx .. => true
  | _ => false

def meets (a b : List Nat) : Bool := a.any (b.contains ·)

def when (condition : Bool) (states : Nat) : Nat := if condition then states else 0

/-- Vector registers a buffer, global, flat or scratch store of more than 64 bits reads as data. The rule
exempts buffer stores with an SGPR offset, which the decoder rejects. -/
def wideStoreData : Instr → List VReg
  | .bufferStores count src _ _ _ | .store count src _ | .scratchStore count src _ =>
    if 3 ≤ count then block src count else []
  | _ => []

/-- Table 11. Its rule for SDWA and OP_SEL covers results whose bit position changes. The decoder only
accepts SDWA that writes the whole register, so the rule never applies. -/
def scalarRules (first second : Instr) : Nat :=
  let sgprs := if first.isValu then first.swrites else []
  let vgprs := if first.isValu then first.vwrites else []
  let exec := [execReg, execReg + 1]
  let vcc := [vccReg, vccReg + 1]
  let bySecond := match second with
    | .movDpp .. | .addDpp .. =>
      max (when (meets vgprs second.vreads) 2) (when (meets sgprs exec) 5)
    | .readfirstlane _ src => when (vgprs.contains src) 1
    | .readlane _ src lane =>
      max (when (vgprs.contains src) 1) (when (meets sgprs (ssrcRegs lane)) 4)
    | .writelane _ _ lane => when (meets sgprs (ssrcRegs lane)) 4
    | .divFmas .. => when (meets sgprs vcc) 4
    | .bufferLoad .. | .bufferStore .. | .bufferStores .. | .load .. | .store .. | .narrowLoad ..
    | .narrowStore .. | .atomic .. => when (meets sgprs second.soperands) 5
    | .permlane32Swap .. => when (meets vgprs second.vreads) 2
    | _ => 0
  let constant := when (second.isValu && meets sgprs second.soperands) 2
  let trans := when (first.isTrans && second.isValu && !second.isTrans && meets vgprs second.vreads) 1
  let storeData := when (meets first.wideStoreData second.vwrites) (if second.isValu then 2 else 1)
  [bySecond, constant, trans, storeData].foldl max 0

/-- States before another instruction may use the result of a BF16 product of `passes` passes.
CDNA4 needs one more than CDNA3 from 4 passes on. No product here has 2 passes. -/
def mfmaResultStates (target : Target) (passes : Nat) : Nat :=
  match target with
  | .gfx942 => passes + 3
  | .gfx950 => passes + 4

/-- States before another product may add to a result it overlaps without matching it. -/
def mfmaAddendStates (target : Target) (passes : Nat) : Nat :=
  match target with
  | .gfx942 => passes + 1
  | .gfx950 => passes + 2

/-- The matrix table. It gives no rule for a product that overwrites the result of another one. That is
taken to be safe when the second has at least as many passes, since it then finishes later. -/
def matrixRules (target : Target) (first second : Instr) : Nat :=
  match first with
  | .mfma _ shape dst _ _ c =>
    let result := block dst shape.outputRegs
    let passes := shape.passes
    match second with
    | .mfma _ shape' dst' a b c' =>
      -- Accumulating into the same registers with as many passes needs no wait.
      let same := c' == .inl dst && shape'.outputRegs == shape.outputRegs && shape'.passes == passes
      let factors := meets result (block a shape'.inputRegs ++ block b shape'.inputRegs)
      let addend := meets result (addendRegs shape' c') && !same
      let overwrites := meets result (block dst' shape'.outputRegs) && decide (shape'.passes < passes)
      max (when (factors || overwrites) (mfmaResultStates target passes))
        (when addend (mfmaAddendStates target passes))
    | _ =>
      let uses := meets result (if second.isValu then second.vregs else second.vreads)
      let overwritesAddend := second.isValu && meets (addendRegs shape c) second.vwrites
      max (when uses (mfmaResultStates target passes)) (when overwritesAddend (passes - 1))
  | _ => when (first.isValu && second.isMfma && meets first.vwrites second.vreads) 2

/-- Wait states required between two instructions. -/
def requiredStates (target : Target) (first second : Instr) : Nat :=
  max (first.scalarRules second) (matrixRules target first second)

/-- The largest requirement, for 8 passes on gfx950. -/
def maxStates : Nat := 12

theorem requiredStates_le (target : Target) (first second : Instr) :
    requiredStates target first second ≤ maxStates := by
  have choose : ∀ condition states, when condition states ≤ states := by
    intro condition states; unfold when; split <;> omega
  have passes : ∀ shape : MfmaShape, shape.passes ≤ 8 := by rintro (_ | _ | _) <;> decide
  have result : ∀ shape : MfmaShape, mfmaResultStates target shape.passes ≤ 12 := by
    intro shape; have := passes shape; cases target <;> simp only [mfmaResultStates] <;> omega
  have addend : ∀ shape : MfmaShape, mfmaAddendStates target shape.passes ≤ 12 := by
    intro shape; have := passes shape; cases target <;> simp only [mfmaAddendStates] <;> omega
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · simp only [scalarRules, List.foldl_cons, List.foldl_nil, Nat.max_le, maxStates]
    refine ⟨⟨⟨⟨by omega, ?_⟩, (choose _ _).trans (by omega)⟩, (choose _ _).trans (by omega)⟩,
      (choose _ _).trans (by split <;> omega)⟩
    split <;>
      first
      | exact Nat.max_le.mpr ⟨(choose _ _).trans (by omega), (choose _ _).trans (by omega)⟩
      | exact (choose _ _).trans (by omega)
      | omega
  · unfold matrixRules
    split
    · rename_i shape _ _ _ _
      have := passes shape
      dsimp only
      split
      · exact Nat.max_le.mpr ⟨(choose _ _).trans (result _), (choose _ _).trans (addend _)⟩
      · exact Nat.max_le.mpr
          ⟨(choose _ _).trans (result _), (choose _ _).trans (by simp only [maxStates]; omega)⟩
    · exact (choose _ _).trans (by simp only [maxStates]; omega)

/-- Wait states an instruction provides to a later one. -/
def providedStates : Instr → Nat
  | .nop states => states
  | _ => 1

/-- No later instruction comes too early after `first`, once `elapsed` wait states have passed. -/
def spacedAfter (target : Target) (first : Instr) : (elapsed : Nat) → List Instr → Bool
  | _, [] => true
  | elapsed, second :: rest =>
    decide (maxStates ≤ elapsed) ||
      (decide (requiredStates target first second ≤ elapsed) &&
        spacedAfter target first (elapsed + second.providedStates) rest)

/-- Every required wait state is present along an executed sequence. -/
def wellSpaced (target : Target) : List Instr → Bool
  | [] => true
  | first :: rest => spacedAfter target first 0 rest && wellSpaced target rest

/-- A missing `s_nop` before a DPP read is reported. -/
example : wellSpaced .gfx950 [.pk2 .gfx950 .add 2 2 4, .movDpp 4 2 .rowHalfMirror] = false := rfl
example : wellSpaced .gfx950 [.pk2 .gfx950 .add 2 2 4, .nop 2, .movDpp 4 2 .rowHalfMirror] = true := rfl

/-- The same distance after a matrix product suffices on gfx942 but not on gfx950. -/
example :
    let use (target : Target) : List Instr :=
      [.mfma target .m32x32x8 16 0 2 (.inr 0), .nop 11, .vop1 .mov 40 (.vgpr 16)]
    wellSpaced .gfx942 (use .gfx942) = true ∧ wellSpaced .gfx950 (use .gfx950) = false := by
  decide

/-- Where execution may continue. Both outcomes of a conditional branch count. -/
def successors (instr : Instr) (next : Nat) : List Nat :=
  match instr with
  | .endpgm => []
  | .branch offset => [(next + offset).toNat]
  | .cbranch _ offset => [next, (next + offset).toNat]
  | _ => [next]

/-- `spacedAfter` along every path from `pc`. Each instruction provides a state, so `fuel` states
beyond `elapsed` end the search. Leaving the program is not a wait-state problem. -/
def pathsSpacedAfter (target : Target) (program : Nat → Option (Instr × Nat)) (first : Instr) :
    (fuel elapsed pc : Nat) → Bool
  | 0, elapsed, _ => decide (maxStates ≤ elapsed)
  | fuel + 1, elapsed, pc =>
    decide (maxStates ≤ elapsed) || match program pc with
      | none => true
      | some (second, size) => decide (requiredStates target first second ≤ elapsed) &&
        (second.successors (pc + size)).all
          (pathsSpacedAfter target program first fuel (elapsed + second.providedStates))

/-- The instruction at `pc` has all its wait states on every path. -/
def spacedAt (target : Target) (program : Nat → Option (Instr × Nat)) (pc : Nat) : Bool :=
  match program pc with
  | none => true
  | some (first, size) =>
    (first.successors (pc + size)).all (pathsSpacedAfter target program first maxStates 0)

/-- Instructions along a path of the control flow graph that starts at `pc`. -/
inductive Path (program : Nat → Option (Instr × Nat)) : (pc : Nat) → List Instr → Prop where
  | nil (pc) : Path program pc []
  | last {pc instr size} (fetch : program pc = some (instr, size)) : Path program pc [instr]
  | step {pc next instr size rest} (fetch : program pc = some (instr, size))
      (successor : next ∈ instr.successors (pc + size)) (path : Path program next rest) :
      Path program pc (instr :: rest)

theorem spacedAfter_of_paths {target program first} :
    ∀ {fuel elapsed pc rest}, pathsSpacedAfter target program first fuel elapsed pc = true →
      Path program pc rest → spacedAfter target first elapsed rest = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro elapsed pc rest checked path
    cases rest with
    | nil => rfl
    | cons second rest =>
      simp only [pathsSpacedAfter, decide_eq_true_eq] at checked
      simp [spacedAfter, checked]
  | succ fuel ih =>
    intro elapsed pc rest checked path
    simp only [pathsSpacedAfter, Bool.or_eq_true, decide_eq_true_eq] at checked
    rcases checked with late | checked
    · cases rest <;> simp [spacedAfter, late]
    · cases path with
      | nil => rfl
      | last fetch =>
        simp only [fetch, Bool.and_eq_true, decide_eq_true_eq] at checked
        simp [spacedAfter, checked.1]
      | step fetch successor path =>
        simp only [fetch, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
        simp [spacedAfter, checked.1, ih (checked.2 _ successor) path]

/-- If every program counter passes the check, every path has the required wait states. -/
theorem wellSpaced_of_spacedAt {target program} (checked : ∀ pc, spacedAt target program pc = true) :
    ∀ {rest pc}, Path program pc rest → wellSpaced target rest = true := by
  intro rest
  induction rest with
  | nil => intro _ _; rfl
  | cons first rest ih =>
    intro pc path
    have here := checked pc
    cases path with
    | last fetch => rfl
    | step fetch successor path =>
      simp only [spacedAt, fetch, List.all_eq_true] at here
      simp only [wellSpaced, spacedAfter_of_paths (here _ successor) path, ih path, Bool.and_self]

/-- `Path` contains what a wave does when it writes registers and continues. -/
theorem effect_successor {instr : Instr} {r : Regs} {next pc : Nat} {writes}
    (h : instr.effect r next = .regs writes pc) : pc ∈ instr.successors next := by
  cases instr
  all_goals
    simp only [Instr.effect, Location.issue] at h
    repeat' split at h
  all_goals
    first
    | simp only [reduceCtorEq] at h
    | (simp only [Effect.regs.injEq] at h
       obtain ⟨_, rfl⟩ := h
       simp [successors])

/-- The program counters of a decoded program that fail the check. -/
def unspaced (target : Target) (program : Nat → Option (Instr × Nat)) (length : Nat) : List Nat :=
  (List.range length).filter fun pc => !spacedAt target program pc

end AMDGPU.Instr
