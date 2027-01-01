import AMDGPU.Semantics.Wave

/-!
Dependencies the hardware does not check, for the instructions modeled here: section 4.5, table 11,
and the matrix dependencies in section 7.5 of the CDNA3 and section 7.6 of the CDNA4 manual. A
program that breaks one may read a stale register, so its execution is outside the machine model
and the check must hold before the model applies.
-/

namespace AMDGPU.Instr

/-- A matrix product as the dependency tables see it. `single` marks binary32 factors, which the tables
call SGEMM. The other formats are XDL. -/
structure MatrixUse where
  single : Bool
  passes : Nat
  dst : VReg
  outputs : Nat
  factors : List VReg
  addend : VReg ⊕ Word

def matrix? : Instr → Option MatrixUse
  | .mfma _ shape dst a b c =>
    some ⟨false, shape.passes, dst, shape.outputRegs,
      block a shape.inputRegs ++ block b shape.inputRegs, c⟩
  | .matrix _ form dst a b c =>
    some ⟨form.format = .f32, form.passes, dst, form.outputRegs,
      block a form.inputRegs ++ block b form.inputRegs, c⟩
  | .matrixScaled _ form dst a b c scaleA scaleB =>
    some ⟨form.format = .f32, form.passes, dst, form.outputRegs,
      scaleA.1 :: scaleB.1 :: (block a form.inputRegs ++ block b form.inputRegs), c⟩
  | _ => none

/-- Vector ALU instructions, which include lane moves and matrix products. -/
def isValu : Instr → Bool
  | .readfirstlane .. | .readlane .. | .writelane .. | .vop1 .. | .vop2 .. | .vop3 .. | .fop2 ..
  | .fop1 .. | .fclamp2 .. | .fclamp3 .. | .fop3 .. | .vcmpGtI32 .. | .vcmp .. | .vcndmask .. | .movDpp .. | .addDpp .. | .pk2 ..
  | .pkFma .. | .pkSel2 .. | .pkSelFma .. | .pkMov .. | .approx .. | .divScale .. | .divFmas ..
  | .divFixup .. | .madU64 .. | .madI64 .. | .mbcnt .. | .addCarry .. | .shift64 ..
  | .permlane32Swap .. | .permlane16Swap .. | .vmov64 .. | .lshlAdd64 .. | .vcmp64 .. | .vcmpSign ..
  | .f64 .. | .f64Scale .. | .f64Fmas .. | .cvtF32F64 .. | .cvtF64F32 .. | .vcmpLtF64 ..
  | .f64Ldexp .. | .cvtIntF64 .. | .cvtF64Int .. | .vcmpF64 .. | .f16 .. | .pkF16 .. | .packBf8 ..
  | .flush .. | .flushCompare .. | .flushPacked .. | .flushScale .. | .flushFmas ..
  | .sdwa .. | .cndmaskSdwa .. | .movDppRows .. | .madConst .. | .mfma .. | .matrix .. | .matrixScaled ..
  | .packFp8 .. | .unpackFp8 .. | .cvtSdwa .. | .vcmpSdwa .. | .cndmaskSign .. | .movDppKeep .. | .fop2Dpp ..
  | .fmaMix .. | .movIndexed .. => true
  | _ => false

def setsMode : Instr → Bool
  | .setMode .. => true
  | _ => false

def loadsLds : Instr → Bool
  | .ldsLoad .. => true
  | _ => false

def isTrans : Instr → Bool
  | .approx .. | .f64 _ .rcp .. | .f64 _ .sqrt .. | .f64 _ .rsq .. => true
  | _ => false

def meets (a b : List Nat) : Bool := a.any (b.contains ·)

def when (condition : Bool) (states : Nat) : Nat := if condition then states else 0

/-- Vector registers a buffer, global, flat or scratch store of more than 64 bits reads as data. A
64-bit comparison and swap reads 128 bits. The rule exempts buffer stores with an SGPR offset. -/
def wideStoreData : Instr → List VReg
  | .store _ _ (.bufferBase _ _ _ (.reg _) _) => []
  | .bufferStores count src _ _ _ | .store count src _ | .scratchStore count src _ =>
    if 3 ≤ count then block src count else []
  | .wideAtomic .cmpswap _ _ data compare => [data, data + 1, compare, compare + 1]
  | _ => []

/-- Results that SDWA or OP_SEL moves within the register. -/
def movesResult : Instr → Bool
  | .sdwa _ _ _ _ place => place != .word
  | .packFp8 _ _ upper _ _ _ _ | .packBf8 _ _ upper _ _ _ | .f16 _ _ upper _ _ _ _ => upper
  | _ => false

/-- Table 11. -/
def scalarRules (first second : Instr) : Nat :=
  let sgprs := if first.isValu then first.swrites else []
  let vgprs := if first.isValu then first.vwrites else []
  let exec := [execReg, execReg + 1]
  let vcc := [vccReg, vccReg + 1]
  let bySecond := match second with
    | .movDpp .. | .movDppRows .. | .addDpp .. | .movDppKeep .. | .fop2Dpp .. =>
      max (when (meets vgprs second.vreads) 2) (when (meets sgprs exec) 5)
    | .readfirstlane _ src => when (vgprs.contains src) 1
    | .readlane _ src lane =>
      max (when (vgprs.contains src) 1) (when (meets sgprs (ssrcRegs lane)) 4)
    | .writelane _ _ lane => when (meets sgprs (ssrcRegs lane)) 4
    | .divFmas .. | .flushFmas .. | .f64Fmas .. => when (meets sgprs vcc) 4
    | .bufferLoad .. | .ldsLoad .. | .bufferStore .. | .bufferStores .. | .load .. | .store .. | .narrowLoad ..
    | .narrowStore .. | .atomic .. | .wideAtomic .. => when (meets sgprs second.soperands) 5
    -- `S_SETREG` after `S_SETREG` of the same register.
    | .setMode .. => when first.setsMode 2
    | .permlane32Swap .. | .permlane16Swap .. => when (meets vgprs second.vreads) 2
    | _ => 0
  let constant := when (second.isValu && meets sgprs second.soperands) 2
  let trans := when (first.isTrans && second.isValu && !second.isTrans && meets vgprs second.vreads) 1
  -- A SALU write of `M0` before a load into LDS.
  let lds := when (!first.isValu && first.swrites.contains m0Reg && second.loadsLds) 1
  let moved := when (first.movesResult && second.isValu && meets vgprs second.vreads) 1
  let storeData := when (meets first.wideStoreData second.vwrites) (if second.isValu then 2 else 1)
  [bySecond, constant, trans, lds, moved, storeData].foldl max 0

/-- States before another instruction may use a result. -/
def matrixResultStates (target : Target) (first : MatrixUse) : Nat :=
  if first.single then first.passes + 2
  else match target with
    | .gfx942 => first.passes + 3
    | .gfx950 => first.passes + 4

/-- States before another product may add to a result it overlaps without matching it. -/
def matrixAddendStates (target : Target) (first second : MatrixUse) : Nat :=
  match first.single, second.single, target with
  | true, false, .gfx950 => 0
  | true, _, _ => first.passes
  | false, _, .gfx942 => first.passes + 1
  | false, _, .gfx950 => first.passes + 2

/-- The matrix tables for products of at least 4 passes. They give no rule for a product that overwrites
the result of another one. That is taken to be safe when the second has at least as many passes, since
it then finishes later. -/
def matrixRules (target : Target) (first second : Instr) : Nat :=
  match first.matrix? with
  | some product =>
    let result := block product.dst product.outputs
    match second.matrix? with
    | some next =>
      -- Accumulating into the same registers with as many passes needs no wait.
      let same := next.addend == .inl product.dst && next.outputs == product.outputs
        && next.passes == product.passes && next.single == product.single
      let addend := meets result (addendBlock next.outputs next.addend) && !same
      let overwrites := meets result (block next.dst next.outputs)
        && decide (next.passes < product.passes)
      max (when (meets result next.factors || overwrites) (matrixResultStates target product))
        (when addend (matrixAddendStates target product next))
    | none =>
      let uses := meets result (if second.isValu then second.vregs else second.vreads)
      let overwritesAddend := second.isValu
        && meets (addendBlock product.outputs product.addend) second.vwrites
      max (when uses (matrixResultStates target product)) (when overwritesAddend (product.passes - 1))
  | none =>
    when (first.isValu && second.matrix?.isSome && meets first.vwrites second.vreads) 2

/-- Wait states required between two instructions. -/
def requiredStates (target : Target) (first second : Instr) : Nat :=
  max (first.scalarRules second) (matrixRules target first second)

/-- The largest requirement, for 8-bit products of 16 passes. -/
def maxStates : Nat := 20

theorem requiredStates_le (target : Target) (first second : Instr) :
    requiredStates target first second ≤ maxStates := by
  have choose : ∀ condition states, when condition states ≤ states := by
    intro condition states; unfold when; split <;> omega
  have products : ∀ form : MatrixForm, form.passes ≤ 16 := by
    rintro ⟨format, large, deep, _⟩
    cases format <;> cases large <;> cases deep <;> simp [MatrixForm.passes]
  have passes : ∀ (instr : Instr) use, instr.matrix? = some use →
      use.passes ≤ 16 := by
    intro instr use found
    cases instr <;> simp only [matrix?, reduceCtorEq, Option.some.injEq] at found
    · rename_i shape _ _ _ _
      subst found
      cases shape <;> simp [MfmaShape.passes]
    · rename_i form _ _ _ _
      subst found
      exact products form
    · rename_i form _ _ _ _ _ _
      subst found
      exact products form
  refine Nat.max_le.mpr ⟨?_, ?_⟩
  · simp only [scalarRules, List.foldl_cons, List.foldl_nil, Nat.max_le, maxStates]
    refine ⟨⟨⟨⟨⟨⟨by omega, ?_⟩, (choose _ _).trans (by omega)⟩, (choose _ _).trans (by omega)⟩, (choose _ _).trans (by omega)⟩,
      (choose _ _).trans (by omega)⟩,
      (choose _ _).trans (by split <;> omega)⟩
    split <;>
      first
      | exact Nat.max_le.mpr ⟨(choose _ _).trans (by omega), (choose _ _).trans (by omega)⟩
      | exact (choose _ _).trans (by omega)
      | omega
  · unfold matrixRules
    split
    · rename_i product found
      have bound := passes first product found
      have result : matrixResultStates target product ≤ 20 := by
        unfold matrixResultStates
        cases target <;> cases single : product.single <;> simp_all <;> omega
      dsimp only
      split
      · rename_i next _
        have addend : matrixAddendStates target product next ≤ 20 := by
          unfold matrixAddendStates
          split <;> simp_all <;> omega
        exact Nat.max_le.mpr ⟨(choose _ _).trans result, (choose _ _).trans addend⟩
      · refine Nat.max_le.mpr ⟨(choose _ _).trans result, (choose _ _).trans ?_⟩
        simp only [maxStates]
        omega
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
