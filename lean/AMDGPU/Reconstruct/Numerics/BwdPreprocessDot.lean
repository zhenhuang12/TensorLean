import AMDGPU.Reconstruct.Numerics.BwdPreprocessDotSpec
import AMDGPU.Reconstruct.Numerics.DotProduct
import Mathlib.Tactic.FinCases

namespace AMDGPU.Reconstruct.Numerics.BwdPreprocess

open Spec.Numerics

/-! ### The instructions -/

/-- `v[dst:dst+1]` gets the low and high bf16 element of `src`, widened. -/
private def widen (dst src : VReg) : List Instr :=
  [.vop2 .and (dst + 1) (.scalar (.lit 0xffff0000)) (.vgpr src),
    .vop2 .lshlrev dst (.scalar (.lit 16)) (.vgpr src)]

/-- The part of the block that stays within a lane. -/
private def localCode : List Instr :=
  widen 18 2 ++ [.waitcnt (some 2) false] ++ widen 20 6 ++ widen 22 3 ++ widen 2 7 ++ widen 6 4 ++
  widen 26 5 ++ widen 4 9 ++ widen 24 8 ++ [.pk2 .gfx950 .mul 2 22 2, .pk2 .gfx950 .mul 4 26 4,
    .waitcnt (some 1) false] ++ widen 8 10 ++ [.waitcnt (some 0) false] ++ widen 22 14 ++
  widen 26 11 ++ widen 10 15 ++ widen 14 12 ++ widen 28 13 ++ widen 12 17 ++ [.pk2 .gfx950 .mul 10 26 10] ++
  widen 26 16 ++ [.pk2 .gfx950 .mul 12 28 12, .pkFma .gfx950 2 18 20 2, .pkFma .gfx950 4 6 24 4,
    .pkFma .gfx950 6 14 26 12,
    .pk2 .gfx950 .add 2 2 4, .pkFma .gfx950 4 8 22 10, .nop 1, .pk2 .gfx950 .add 4 4 6, .vop1 .mov 6 (.vgpr 2),
    .vop1 .mov 7 (.vgpr 4), .vop1 .mov 4 (.vgpr 3), .pk2 .gfx950 .add 2 6 4, .nop 2]

/-- Fetch `v2` and `v3` from other lanes. -/
private def fetch (dst src : VReg) (select : Dpp) : List Instr :=
  [.movDpp dst src select, .movDpp (dst + 1) (src + 1) select]

private def reductions : List Instr :=
  fetch 4 2 (.rowRor 8) ++ .pk2 .gfx950 .add 2 2 4 :: .nop 2 ::
  (fetch 4 2 .rowHalfMirror ++ .nop 1 :: (fetch 4 4 (.quadPerm 3 2 1 0) ++ .pk2 .gfx950 .add 2 2 4 ::
    .nop 2 :: (fetch 4 2 (.quadPerm 2 3 0 1) ++ .pk2 .gfx950 .add 2 2 4 :: .nop 2 ::
      (fetch 4 2 (.quadPerm 1 0 3 2) ++ [.pk2 .gfx950 .add 2 2 4]))))

theorem code_eq : code = localCode ++ reductions := by decide +kernel

theorem code_expected : CodeExpected := by
  refine ⟨by decide +kernel, by decide +kernel, fun regs => ?_⟩
  rw [code_eq]
  rfl

/-! ### One lane -/

/-- The registers of a lane. -/
def view (regs : Regs) (index : Fin 64) (reg : VReg) : Word := (regs.vgpr reg)[index]

private def localSource (state : VReg → Word) : VSrc → Option Word
  | .vgpr reg => some (state reg)
  | .scalar (.lit value) => some value
  | .scalar (.reg _) => none

/-- What a lane-local instruction does to an active lane. -/
private def localEffect (state : VReg → Word) : Instr → Option (VReg → Word)
  | .nop _ | .waitcnt _ _ => some state
  | .vop1 op dst a => do
    return Function.update state dst (op.eval (← localSource state a))
  | .vop2 op dst a b => do
    return Function.update state dst (op.eval (← localSource state a) (← localSource state b))
  | .pk2 target op dst a b =>
    some (Function.update (Function.update state dst (op.eval target (state a) (state b))) (dst + 1)
      (op.eval target (state (a + 1)) (state (b + 1))))
  | .pkFma target dst a b c =>
    some (Function.update (Function.update state dst (F32.fma target (state a) (state b) (state c)))
      (dst + 1) (F32.fma target (state (a + 1)) (state (b + 1)) (state (c + 1))))
  | _ => none

private def localRun : List Instr → (VReg → Word) → Option (VReg → Word)
  | [], state => some state
  | instr :: rest, state => (localEffect state instr).bind (localRun rest)

theorem view_set (regs : Regs) (dst : VReg) (value : Lanes Word) (index : Fin 64)
    (active : regs.exec[index] = true) :
    view (regs.set (.v dst regs.exec value)) index =
      Function.update (view regs index) dst value[index] := by
  funext reg
  by_cases same : reg = dst
  · subst same
    simp only [view, Regs.set, Function.update_self, mergeLanes, Fin.getElem_fin,
      Vector.getElem_ofFn]
    exact ite_eq_left active
  · simp [view, Regs.set, Function.update_of_ne same]

theorem exec_set (regs : Regs) (dst : VReg) (mask : Lanes Bool) (value : Lanes Word) :
    (regs.set (.v dst mask value)).exec = regs.exec := rfl

private theorem source_eq {regs : Regs} {index : Fin 64} {source : VSrc} {value : Word}
    (h : localSource (view regs index) source = some value) : regs.vsrc index source = value := by
  rcases source with _ | _ | _ <;> simp_all [localSource, Regs.vsrc, Regs.ssrc, view]

/-- A lane-local instruction leaves `EXEC` and acts on each active lane alone. -/
private theorem local_step {instr : Instr} {rest : List Instr} {regs after : Regs}
    (h : run (instr :: rest) regs = some after) (isLocal : ∃ state, (localEffect state instr).isSome) :
    ∃ next, run rest next = some after ∧ next.exec = regs.exec ∧
      ∀ index, regs.exec[index] = true →
        localEffect (view regs index) instr = some (view next index) := by
  have ofFn (f : Fin 64 → Word) (index : Fin 64) : (Vector.ofFn f)[index] = f index := by simp
  cases instr
  case nop => exact ⟨regs, h, rfl, fun _ _ => rfl⟩
  case waitcnt => exact ⟨regs, h, rfl, fun _ _ => rfl⟩
  case vop1 op dst a =>
    refine ⟨_, h, rfl, fun index active => ?_⟩
    obtain ⟨value, eq⟩ : ∃ value, localSource (view regs index) a = some value := by
      obtain ⟨state, some⟩ := isLocal
      rcases a with _ | _ | _ <;> simp_all [localEffect, localSource]
    simp only [Regs.setAll, List.foldl, view_set regs _ _ _ active, ofFn, localEffect, eq,
      source_eq eq]
    rfl
  case vop2 op dst a b =>
    refine ⟨_, h, rfl, fun index active => ?_⟩
    obtain ⟨⟨x, eqA⟩, ⟨y, eqB⟩⟩ : (∃ value, localSource (view regs index) a = some value) ∧
        ∃ value, localSource (view regs index) b = some value := by
      obtain ⟨state, some⟩ := isLocal
      rcases a with _ | _ | _ <;> rcases b with _ | _ | _ <;> simp_all [localEffect, localSource]
    simp only [Regs.setAll, List.foldl, view_set regs _ _ _ active, ofFn, localEffect, eqA, eqB,
      source_eq eqA, source_eq eqB]
    rfl
  case pk2 target op dst a b =>
    refine ⟨_, h, rfl, fun index active => ?_⟩
    have second := view_set (regs.set (.v dst regs.exec
      (Vector.ofFn fun lane => op.eval target (regs.vgpr a)[lane] (regs.vgpr b)[lane]))) (dst + 1)
      (Vector.ofFn fun lane => op.eval target (regs.vgpr (a + 1))[lane] (regs.vgpr (b + 1))[lane])
      index active
    simp only [exec_set, view_set regs _ _ _ active, ofFn] at second
    simp only [Regs.setAll, List.foldl, second, localEffect]
    rfl
  case pkFma target dst a b c =>
    refine ⟨_, h, rfl, fun index active => ?_⟩
    have second := view_set (regs.set (.v dst regs.exec
      (Vector.ofFn fun lane =>
        F32.fma target (regs.vgpr a)[lane] (regs.vgpr b)[lane] (regs.vgpr c)[lane]))) (dst + 1)
      (Vector.ofFn fun lane => F32.fma target (regs.vgpr (a + 1))[lane] (regs.vgpr (b + 1))[lane]
        (regs.vgpr (c + 1))[lane]) index active
    simp only [exec_set, view_set regs _ _ _ active, ofFn] at second
    simp only [Regs.setAll, List.foldl, second, localEffect]
    rfl
  all_goals simp [localEffect] at isLocal

private theorem local_run {first rest : List Instr} {regs after : Regs}
    (h : run (first ++ rest) regs = some after)
    (isLocal : ∀ instr ∈ first, ∃ state, (localEffect state instr).isSome) :
    ∃ next, run rest next = some after ∧ next.exec = regs.exec ∧
      ∀ index, regs.exec[index] = true →
        localRun first (view regs index) = some (view next index) := by
  induction first generalizing regs with
  | nil => exact ⟨regs, h, rfl, fun _ _ => rfl⟩
  | cons instr first ih =>
    obtain ⟨middle, h, exec, step⟩ := local_step h (isLocal instr List.mem_cons_self)
    obtain ⟨next, h, exec', steps⟩ := ih h fun i member => isLocal i (List.mem_cons_of_mem _ member)
    refine ⟨next, h, exec'.trans exec, fun index active => ?_⟩
    rw [localRun, step index active]
    exact steps index (by rw [exec]; exact active)

/-! ### The expression tree -/

/-- A bf16 element widened to binary32 as the block does it. -/
def widened (high : Bool) (word : Word) : Word :=
  if high then 0xffff0000 &&& word else word <<< 16

/-- Four products of one half: `(p0 + p1) + (p2 + p3)`, two of them fused. -/
def halfTree (state : VReg → Word) (base : VReg) (high : Bool) : DotTree :=
  let a (k : ℕ) := widened high (state (base + k))
  let b (k : ℕ) := widened high (state (base + 4 + k))
  .add (.fma (a 0) (b 0) (.mul (a 1) (b 1))) (.fma (a 2) (b 2) (.mul (a 3) (b 3)))

def laneTree (state : VReg → Word) (base : VReg) : DotTree :=
  .add (halfTree state base false) (halfTree state base true)

set_option maxHeartbeats 400000 in
private theorem local_result (state next : VReg → Word) (h : localRun localCode state = some next)
    (second : Bool) :
    next (resultReg second) = (laneTree state (operandBase second)).value .gfx950 := by
  simp only [localCode, widen, List.cons_append, List.nil_append, localRun, localEffect,
    localSource, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq,
    Function.update_apply, Nat.reduceAdd, Nat.reduceEqDiff, ite_true, ite_false,
    OfNat.ofNat_eq_ofNat] at h
  subst h
  cases second <;>
    simp [resultReg, operandBase, laneTree, halfTree, widened, DotTree.value, VOp1.eval, VOp2.eval,
      PkOp2.eval]

/-- Add the value of another column. -/
def combine (other : Fin 16 → Fin 16) (trees : Fin 16 → DotTree) (column : Fin 16) : DotTree :=
  .add (trees column) (trees (other column))

/-- The whole computation of a row, as each column sees it. -/
def rowTree (trees : Fin 16 → DotTree) : Fin 16 → DotTree :=
  combine (· ^^^ 1) (combine (· ^^^ 2) (combine (· ^^^ 4) (combine (· + 8) trees)))

/-! ### Reductions across lanes -/

theorem active_of_eq {regs : Regs} {index source : Fin 64} (same : index = source)
    (active : regs.exec[source] = true) : regs.exec[index] = true := by
  subst same
  exact active

/-- All lanes of a row are active and hold the values of `trees` in the result registers. -/
def Holds (regs : Regs) (row : Fin 4) (trees : Bool → Fin 16 → DotTree) : Prop :=
  (∀ column, regs.exec[lane row column] = true) ∧
    ∀ second column, view regs (lane row column) (resultReg second) = (trees second column).value .gfx950

private theorem dpp_view (regs : Regs) (dst src : VReg) (select : Dpp) (index : Fin 64)
    (ranged : select.inRange index = true) (active : regs.exec[index] = true)
    (sourceActive : regs.exec[select.source index] = true) :
    view (regs.set (.v dst regs.exec (Vector.ofFn (regs.fetch select src)))) index =
      Function.update (view regs index) dst (view regs (select.source index) src) := by
  have value : (Vector.ofFn (regs.fetch select src))[index] =
      view regs (select.source index) src := by
    rw [Fin.getElem_fin, Vector.getElem_ofFn]
    exact ite_eq_left (by rw [ranged, sourceActive]; rfl)
  rw [view_set regs _ _ _ active, value]

/-- A fetch of a register pair from another column. -/
private theorem fetch_run {dst src : VReg} {select : Dpp} {rest : List Instr} {regs after : Regs}
    (h : run (fetch dst src select ++ rest) regs = some after) {row : Fin 4}
    {other : Fin 16 → Fin 16} (ranged : ∀ lane, select.inRange lane = true)
    (source : ∀ column, select.source (lane row column) = lane row (other column))
    (active : ∀ column, regs.exec[lane row column] = true) (apart : src + 1 ≠ dst) :
    ∃ next, run rest next = some after ∧ next.exec = regs.exec ∧ ∀ column,
      view next (lane row column) = Function.update (Function.update (view regs (lane row column))
        dst (view regs (lane row (other column)) src)) (dst + 1)
        (view regs (lane row (other column)) (src + 1)) := by
  refine ⟨_, h, rfl, fun column => ?_⟩
  have first (column : Fin 16) := dpp_view regs dst src select (lane row column) (ranged _) (active column)
    (active_of_eq (source column) (active _))
  have second := dpp_view (regs.set (.v dst regs.exec (Vector.ofFn (regs.fetch select src))))
    (dst + 1) (src + 1) select (lane row column) (ranged _) (active column) (active_of_eq (source column) (active _))
  refine second.trans ?_
  rw [first column, source column, first (other column), Function.update_of_ne apart]

private theorem add_run {rest : List Instr} {regs after : Regs}
    (h : run (.pk2 .gfx950 .add 2 2 4 :: rest) regs = some after) :
    ∃ next, run rest next = some after ∧ next.exec = regs.exec ∧ ∀ index,
      regs.exec[index] = true → ∀ second, view next index (resultReg second) =
        F32.add .gfx950 (view regs index (resultReg second)) (view regs index (resultReg second + 2)) := by
  obtain ⟨next, h, exec, step⟩ := local_step h ⟨fun _ => 0, rfl⟩
  refine ⟨next, h, exec, fun index active second => ?_⟩
  rw [← Option.some.inj (step index active)]
  cases second <;> rfl

private theorem nop_run {states : ℕ} {rest : List Instr} {regs : Regs} :
    run (.nop states :: rest) regs = run rest regs := rfl

/-- One reduction: fetch from `other`, then add. -/
private theorem reduce_run {select : Dpp} {rest : List Instr} {regs after : Regs}
    (h : run (fetch 4 2 select ++ (.pk2 .gfx950 .add 2 2 4 :: rest)) regs = some after) {row : Fin 4}
    {trees : Bool → Fin 16 → DotTree} (holds : Holds regs row trees) {other : Fin 16 → Fin 16}
    (ranged : ∀ lane, select.inRange lane = true)
    (source : ∀ column, select.source (lane row column) = lane row (other column)) :
    ∃ next, run rest next = some after ∧
      Holds next row fun second => combine other (trees second) := by
  obtain ⟨middle, h, exec, fetched⟩ := fetch_run h ranged source holds.1 (by norm_num)
  obtain ⟨next, h, exec', added⟩ := add_run h
  refine ⟨next, h, fun column => by rw [exec', exec]; exact holds.1 column, fun second column => ?_⟩
  rw [added _ (by rw [exec]; exact holds.1 column), fetched]
  simp only [combine, DotTree.value, ← holds.2]
  cases second <;> rfl

private theorem reductions_run {regs after : Regs} (h : run reductions regs = some after)
    {row : Fin 4} {trees : Bool → Fin 16 → DotTree} (holds : Holds regs row trees) :
    Holds after row fun second => rowTree (trees second) := by
  have ror : ∀ (row : Fin 4) (column : Fin 16),
      (Dpp.rowRor 8).source (lane row column) = lane row (column + 8) := by decide
  have mirror : ∀ (row : Fin 4) (column : Fin 16),
      Dpp.rowHalfMirror.source (lane row column) = lane row (column ^^^ 7) := by decide
  have reverse : ∀ (row : Fin 4) (column : Fin 16),
      (Dpp.quadPerm 3 2 1 0).source (lane row column) = lane row (column ^^^ 3) := by decide
  have pairs : ∀ (row : Fin 4) (column : Fin 16),
      (Dpp.quadPerm 2 3 0 1).source (lane row column) = lane row (column ^^^ 2) := by decide
  have neighbours : ∀ (row : Fin 4) (column : Fin 16),
      (Dpp.quadPerm 1 0 3 2).source (lane row column) = lane row (column ^^^ 1) := by decide
  obtain ⟨first, h, holds⟩ := reduce_run h holds (fun _ => rfl) (ror row)
  rw [nop_run] at h
  -- The second reduction fetches twice: 7 - i within the half row, then 3 - i within the quad.
  obtain ⟨mirrored, h, exec, fetched⟩ :=
    fetch_run h (fun _ => rfl) (mirror row) holds.1 (by norm_num)
  rw [nop_run] at h
  obtain ⟨reversed, h, exec', fetched'⟩ := fetch_run h (fun _ => rfl) (reverse row)
    (fun column => by rw [exec]; exact holds.1 column) (by norm_num)
  obtain ⟨second, h, exec'', added⟩ := add_run h
  have holds : Holds second row fun side =>
      combine (· ^^^ 4) (combine (· + 8) (trees side)) := by
    refine ⟨fun column => by rw [exec'', exec', exec]; exact holds.1 column, fun side column => ?_⟩
    have twice : (column ^^^ 3) ^^^ 7 = column ^^^ 4 := by revert column; decide
    rw [added _ (by rw [exec', exec]; exact holds.1 column), fetched', fetched, fetched]
    change _ = F32.add .gfx950 ((combine (· + 8) (trees side) column).value .gfx950)
      ((combine (· + 8) (trees side) (column ^^^ 4)).value .gfx950)
    rw [← twice, ← holds.2, ← holds.2]
    cases side <;> rfl
  rw [nop_run] at h
  obtain ⟨third, h, holds⟩ := reduce_run h holds (fun _ => rfl) (pairs row)
  rw [nop_run] at h
  obtain ⟨last, h, holds⟩ := reduce_run h holds (fun _ => rfl) (neighbours row)
  cases Option.some.inj h
  exact holds

/-- The block computes the row's tree in both result registers of every column. -/
theorem code_run {regs after : Regs} (h : run code regs = some after) {row : Fin 4}
    (active : ∀ column, regs.exec[lane row column] = true) (second : Bool) (column : Fin 16) :
    (after.vgpr (resultReg second))[lane row column] =
      (rowTree (fun column => laneTree (view regs (lane row column)) (operandBase second))
        column).value .gfx950 := by
  rw [code_eq] at h
  obtain ⟨middle, h, exec, lanes⟩ := local_run h (by
    intro instr member
    refine ⟨fun _ => 0, ?_⟩
    revert instr
    exact List.forall_iff_forall_mem.mp (by simp [localCode, widen, localEffect, localSource]))
  have holds : Holds middle row fun second column =>
      laneTree (view regs (lane row column)) (operandBase second) :=
    ⟨fun column => by rw [exec]; exact active column, fun second column =>
      local_result _ _ (lanes _ (active column)) second⟩
  exact (reductions_run h holds).2 second column

/-! ### Sums over the tree -/

/-- The sum of `f` over the products of a tree. -/
def total (f : Word × Word → ℚ) (tree : DotTree) : ℚ := (tree.pairs.map f).sum

theorem total_add (f : Word × Word → ℚ) (left right : DotTree) :
    total f (.add left right) = total f left + total f right := by
  simp [total, DotTree.pairs]

theorem total_row (f : Word × Word → ℚ) (trees : Fin 16 → DotTree) (column : Fin 16) :
    total f (rowTree trees column) = ∑ other, total f (trees other) := by
  simp only [rowTree, combine, total_add]
  generalize values : (fun other => total f (trees other)) = g
  have each (other : Fin 16) : total f (trees other) = g other := by rw [← values]
  simp only [each]
  fin_cases column <;> simp [Fin.sum_univ_succ] <;> ring!

/-- The factors of product `k` of a half. -/
def operands (state : VReg → Word) (base : VReg) (k : Fin 4) (high : Bool) : Word × Word :=
  (widened high (state (base + k)), widened high (state (base + 4 + k)))

theorem total_lane (f : Word × Word → ℚ) (state : VReg → Word) (base : VReg) :
    total f (laneTree state base) = ∑ k, ∑ high, f (operands state base k high) := by
  simp [total, laneTree, halfTree, DotTree.pairs, operands, Fin.sum_univ_succ]
  ring

theorem mem_lane {state : VReg → Word} {base : VReg} {pair : Word × Word}
    (member : pair ∈ (laneTree state base).pairs) : ∃ k high, pair = operands state base k high := by
  simp only [laneTree, halfTree, DotTree.pairs, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with ((h | h) | (h | h)) | ((h | h) | (h | h))
  · exact ⟨0, false, by simp [h, operands]⟩
  · exact ⟨1, false, by simp [h, operands]⟩
  · exact ⟨2, false, by simp [h, operands]⟩
  · exact ⟨3, false, by simp [h, operands]⟩
  · exact ⟨0, true, by simp [h, operands]⟩
  · exact ⟨1, true, by simp [h, operands]⟩
  · exact ⟨2, true, by simp [h, operands]⟩
  · exact ⟨3, true, by simp [h, operands]⟩

theorem mem_row {trees : Fin 16 → DotTree} {column : Fin 16} {pair : Word × Word}
    (member : pair ∈ (rowTree trees column).pairs) : ∃ other, pair ∈ (trees other).pairs := by
  simp only [rowTree, combine, DotTree.pairs, List.mem_append] at member
  rcases member with (((h | h) | (h | h)) | ((h | h) | (h | h))) |
    (((h | h) | (h | h)) | ((h | h) | (h | h))) <;> exact ⟨_, h⟩

theorem number?_widened (high : Bool) (word : Word) :
    F32.number? (widened high word) = bf16Number? (half high word) := by
  obtain ⟨_, low, top⟩ := F32.bf16_widen_expected
  cases high
  · simp only [F32.number?, bf16Number?, widened, half, Bool.false_eq_true, ite_false, low]
    rfl
  · simp only [F32.number?, bf16Number?, widened, half, ite_true, top]
    rfl

/-! ### The error -/

theorem dot_error_expected : DotErrorExpected := by
  intro regs after row active h second inputs range column
  rw [code_run h active second column]
  generalize states : (fun column => laneTree (view regs (lane row column)) (operandBase second)) =
    trees
  have tree (other : Fin 16) :
      trees other = laneTree (view regs (lane row other)) (operandBase second) := by rw [← states]
  have leftNumber (other : Fin 16) (k : Fin 4) (high : Bool) :=
    (number?_widened high _).trans (inputs.left_eq other k high)
  have rightNumber (other : Fin 16) (k : Fin 4) (high : Bool) :=
    (number?_widened high _).trans (inputs.right_eq other k high)
  have products (other : Fin 16) (k : Fin 4) (high : Bool) :
      product (operands (view regs (lane row other)) (operandBase second) k high) =
        inputs.left other k high * inputs.right other k high := by
    simp only [product, numberOf, operands, view, leftNumber, rightNumber, Option.getD_some]
  have exact : (rowTree trees column).exact = inputs.dot := by
    change total product _ = _
    simp only [total_row, tree, total_lane, products, Inputs.dot]
  have magnitude : (rowTree trees column).magnitude = inputs.magnitude := by
    change total (fun pair => |product pair|) _ = _
    simp only [total_row, tree, total_lane, products, Inputs.magnitude]
  have depth : (rowTree trees column).growth = growth := by
    simp [DotTree.growth, growth, rowTree, combine, tree, laneTree, halfTree, DotTree.depth]
  have length : (rowTree trees column).pairs.length = 128 := by
    simp [rowTree, combine, tree, laneTree, halfTree, DotTree.pairs]
  have underflow : (rowTree trees column).underflow = growth * 128 * eta32 := by
    rw [DotTree.underflow, depth, length]
    norm_num
  have finite : (rowTree trees column).FiniteOperands := by
    intro pair member
    obtain ⟨other, member⟩ := mem_row member
    rw [tree] at member
    obtain ⟨k, high, rfl⟩ := mem_lane member
    exact ⟨Option.isSome_of_eq_some (leftNumber other k high),
      Option.isSome_of_eq_some (rightNumber other k high)⟩
  have bound := forward_error_expected .gfx950 (rowTree trees column) finite
    (by rw [DotTree.InRange, depth, magnitude, underflow]; exact range)
  rwa [exact, depth, magnitude, underflow] at bound

theorem spec_range_error_expected : SpecRangeErrorExpected := by
  intro regs after row active h second inputs bounded column
  have small : inputs.magnitude ≤ 4608 := by
    have each (other : Fin 16) (k : Fin 4) (high : Bool) :
        |inputs.left other k high * inputs.right other k high| ≤ 36 := by
      obtain ⟨left, right⟩ := bounded other k high
      rw [abs_mul]
      calc _ ≤ (6 : ℚ) * 6 := mul_le_mul left right (abs_nonneg _) (by norm_num)
        _ = 36 := by norm_num
    calc inputs.magnitude ≤ ∑ _ : Fin 16, ∑ _ : Fin 4, ∑ _ : Bool, (36 : ℚ) :=
          Finset.sum_le_sum fun other _ => Finset.sum_le_sum fun k _ =>
            Finset.sum_le_sum fun high _ => each other k high
      _ = 4608 := by simp; norm_num
  have nonneg : 0 ≤ inputs.magnitude :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      abs_nonneg _
  have growthPos : 1 ≤ growth := one_le_pow₀ (by linarith [unit32_pos])
  have top : growth * 4608 + growth * 128 * eta32 < 4609 := by
    norm_num [growth, unit32, eta32]
  have error : (growth - 1) * 4608 + growth * 128 * eta32 ≤ 9 / 4000 := by
    norm_num [growth, unit32, eta32]
  have scaled : growth * inputs.magnitude ≤ growth * 4608 := by gcongr
  have scaled' : (growth - 1) * inputs.magnitude ≤ (growth - 1) * 4608 :=
    mul_le_mul_of_nonneg_left small (by linarith)
  obtain ⟨result, value, close⟩ := dot_error_expected regs after row active h second inputs (by
    have := eta32_pos
    rw [F32.NoOverflow, F32.maxFinite_eq, abs_of_nonneg (by positivity)]
    refine lt_of_le_of_lt (by linarith) (lt_trans top ?_)
    norm_num) column
  exact ⟨result, value, close.trans (by linarith)⟩

theorem stronger_than_ptx_expected : StrongerThanPtxExpected := by
  intro exact
  have relative : 0 ≤ ptxRelative * |exact| := by unfold ptxRelative; positivity
  have absolute : 9 / 4000 < ptxAbsolute := by norm_num [ptxAbsolute]
  linarith

end AMDGPU.Reconstruct.Numerics.BwdPreprocess
