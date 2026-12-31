import AMDGPU.Shared.KernelLayout
import Spec.Numerics.InputRange
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic

/-!
Proof support for `Reads`, `Writes` and `Passes`: the tactic is given the position of a tensor in the
layout, reads its entry off the shape, and leaves the equation between two integer offsets.
-/

namespace AMDGPU.Shared

open Spec Spec.Layout

/-- A condition of the source, stored as `1` or `0`, tested again. -/
theorem flag_iff (p : Prop) [Decidable p] : (if p then (1 : ℤ) else 0) ≠ 0 ↔ p := by
  split <;> simp [*]

theorem ite_iff_congr {α : Type} {p q : Prop} [Decidable p] [Decidable q] (same : p ↔ q) (x y : α) :
    (if p then x else y) = if q then x else y := by
  by_cases holds : q
  · rw [ite_eq_left (same.mpr holds), ite_eq_left holds]
  · rw [ite_eq_right (mt same.mp holds), ite_eq_right holds]

theorem min_of_lt (x y : ℤ) : (if x < y then x else y) = min x y := by
  rw [min_def]
  split_ifs <;> omega

theorem entryAt?_dim {α : Type} {size : ℕ} {rest : Fin size → Shape}
    (x : (Shape.dim size rest).Tensor α) (i : Fin size) (index : List ℕ) :
    entryAt? (.dim size rest) x (i.val :: index) = entryAt? (rest i) (x i) index := by
  simp [entryAt?]

theorem places_of {T β : Type} {env : SourceEnv} {view : TensorLayout T} {values : T}
    {index : List ℕ} {value : β} {base offset : ℤ} {offsets : view.shape.Tensor Expr}
    {baseExpr offsetExpr : Expr} {entry : view.α} {storage : Storage} {magnitude : Option β}
    (hasOffsets : view.f_layout = some offsets)
    (baseEntry : entryAt? view.shape view.var index = some baseExpr)
    (offsetEntry : entryAt? view.shape offsets index = some offsetExpr)
    (valueEntry : entryAt? view.shape (view.tensor values) index = some entry)
    (storageEq : storageOf env view = storage) (same : view.α = β) (valueEq : cast same entry = value)
    (magnitudeEq : (view.scale.bind fun scale => entryAt? view.shape (scale values) index).map
      (cast same) = magnitude)
    (baseEq : exprValue env baseExpr = base) (offsetEq : exprValue env offsetExpr = offset) :
    Places env view values index value base offset storage magnitude := by
  refine ⟨?_, ?_, storageEq, same, ?_, magnitudeEq⟩
  · rw [baseAt, baseEntry, Option.map_some, baseEq]
  · rw [offsetAt, hasOffsets, Option.bind_some, offsetEntry, Option.map_some, offsetEq]
  · rw [valueEntry, Option.map_some, valueEq]

/-- `places_of` for an output with a magnitude. -/
theorem places_scaled_of {T β : Type} {env : SourceEnv} {view : TensorLayout T} {values : T}
    {index : List ℕ} {value magnitude : β} {base offset : ℤ} {offsets : view.shape.Tensor Expr}
    {scale : T → view.shape.Tensor view.α} {baseExpr offsetExpr : Expr} {entry scaleEntry : view.α}
    {storage : Storage}
    (hasOffsets : view.f_layout = some offsets) (hasScale : view.scale = some scale)
    (baseEntry : entryAt? view.shape view.var index = some baseExpr)
    (offsetEntry : entryAt? view.shape offsets index = some offsetExpr)
    (valueEntry : entryAt? view.shape (view.tensor values) index = some entry)
    (magnitudeEntry : entryAt? view.shape (scale values) index = some scaleEntry)
    (storageEq : storageOf env view = storage) (same : view.α = β) (valueEq : cast same entry = value)
    (magnitudeEq : cast same scaleEntry = magnitude)
    (baseEq : exprValue env baseExpr = base) (offsetEq : exprValue env offsetExpr = offset) :
    Places env view values index value base offset storage (some magnitude) :=
  places_of hasOffsets baseEntry offsetEntry valueEntry storageEq same valueEq
    (by rw [hasScale, Option.bind_some, magnitudeEntry, Option.map_some, magnitudeEq]) baseEq offsetEq

theorem reads_of {State In Out β : Type} {layout : Spec.Layout State In Out} {env : SourceEnv}
    {state : State} {input : In} {index : List ℕ} {value : β} {base offset : ℤ} {storage : Storage}
    (position : ℕ) {view : TensorLayout (State × In)} (found : layout.inputs[position]? = some view)
    (places : Places env view (state, input) index value base offset storage none) :
    Reads layout env state input index value base offset storage :=
  ⟨view, List.mem_of_getElem? found, places⟩

theorem writes_of {State In Out β : Type} {layout : Spec.Layout State In Out} {env : SourceEnv}
    {outcome : Outcome State In Out} {index : List ℕ} {value : β} {base offset : ℤ} {storage : Storage}
    {magnitude : Option β} (position : ℕ) {view : TensorLayout (Outcome State In Out)}
    (found : layout.outputs[position]? = some view)
    (places : Places env view outcome index value base offset storage magnitude) :
    Writes layout env outcome index value base offset storage magnitude :=
  ⟨view, List.mem_of_getElem? found, places⟩

theorem maps_of {State In Out : Type} {layout : Spec.Layout State In Out} {env : SourceEnv} {base : ℤ}
    {storage : Storage} (position : ℕ) {view : TensorLayout (State × In)}
    (found : layout.inputs[position]? = some view) (alone : view.f_layout.isNone)
    (baseEq : baseAt env view [] = some base) (storageEq : storageOf env view = storage) :
    Maps layout env base storage :=
  ⟨view, List.mem_of_getElem? found, alone, baseEq, storageEq⟩

theorem derives_of {State In Out β : Type} {layout : Spec.Layout State In Out} {env : SourceEnv}
    {state : State} {input : In} {index : List ℕ} {value : β} {number : ℤ} (position : ℕ)
    {view : TensorLayout (State × In)} {baseExpr : Expr} {entry : view.α}
    (found : layout.inputs[position]? = some view) (scalar : view.f_layout.isNone)
    (baseEntry : entryAt? view.shape view.var index = some baseExpr)
    (valueEntry : entryAt? view.shape (view.tensor (state, input)) index = some entry)
    (same : view.α = β) (valueEq : cast same entry = value)
    (baseEq : exprValue env baseExpr = number) :
    Derives layout env state input index value number :=
  ⟨view, List.mem_of_getElem? found, scalar, by rw [baseAt, baseEntry, Option.map_some, baseEq], same,
    by rw [valueEntry, Option.map_some, valueEq]⟩

theorem stores_of {State In Out β : Type} {layout : Spec.Layout State In Out} {env : SourceEnv}
    {outcome : Outcome State In Out} {index : List ℕ} {value : β} {number : ℤ} (position : ℕ)
    {view : TensorLayout (Outcome State In Out)} {baseExpr : Expr} {entry : view.α}
    (found : layout.outputs[position]? = some view) (scalar : view.f_layout.isNone)
    (baseEntry : entryAt? view.shape view.var index = some baseExpr)
    (valueEntry : entryAt? view.shape (view.tensor outcome) index = some entry)
    (same : view.α = β) (valueEq : cast same entry = value)
    (baseEq : exprValue env baseExpr = number) :
    Stores layout env outcome index value number :=
  ⟨view, List.mem_of_getElem? found, scalar, by rw [baseAt, baseEntry, Option.map_some, baseEq], same,
    by rw [valueEntry, Option.map_some, valueEq]⟩

theorem passes_of {State In Out β : Type} {layout : Spec.Layout State In Out} {state : State}
    {input : In} {name : String} {value : β} (position : ℕ)
    {view : TensorLayout (State × In)} (found : layout.inputs[position]? = some view)
    (scalar : view.f_layout.isNone) (named : entryAt? view.shape view.var [] = some (.var name))
    (same : view.α = β)
    (valueEq : (entryAt? view.shape (view.tensor (state, input)) []).map (cast same) = some value) :
    Passes layout state input name value :=
  ⟨view, List.mem_of_getElem? found, scalar, named, same, valueEq⟩

/-- The two choices a layout makes from the width of a swizzle atom. -/
def widthChoice (width : Expr) (at64 at32 at16 other : ℤ) : Expr :=
  .ite (.eq (.mod width (.lit 64)) (.lit 0)) (.lit at64)
    (.ite (.eq (.mod width (.lit 32)) (.lit 0)) (.lit at32)
      (.ite (.eq (.mod width (.lit 16)) (.lit 0)) (.lit at16) (.lit other)))

theorem value_widthChoice (env : SourceEnv) (width : Expr) (at64 at32 at16 other : ℤ) :
    exprValue env (widthChoice width at64 at32 at16 other) =
      if (exprValue env width).tmod 64 = 0 then at64 else if (exprValue env width).tmod 32 = 0 then at32
      else if (exprValue env width).tmod 16 = 0 then at16 else other := by
  by_cases by64 : (exprValue env width).tmod 64 = 0 <;>
    by_cases by32 : (exprValue env width).tmod 32 = 0 <;>
    by_cases by16 : (exprValue env width).tmod 16 = 0 <;>
    simp [widthChoice, exprValue, by64, by32, by16]

theorem atomStorage_of {T : Type} {env : SourceEnv} {view : TensorLayout T} {width rows : Expr}
    {widthValue rowsValue : ℤ} {tolerance : Option Tolerance}
    (toleranceEq : view.tolerance = tolerance)
    (boxEq : view.box = some [widthChoice width 64 32 16 8, rows, .lit 1, .lit 1])
    (swizzleEq : view.swizzle = some (widthChoice width 128 64 32 0))
    (extentEq : view.extent = none) (allocatedEq : view.allocated = none)
    (workspaceEq : view.workspace = false) (widthEq : exprValue env width = widthValue)
    (rowsEq : exprValue env rows = rowsValue) :
    storageOf env view = atomStorage widthValue rowsValue tolerance := by
  subst widthEq rowsEq
  simp only [storageOf, atomStorage, toleranceEq, boxEq, swizzleEq, extentEq, allocatedEq, workspaceEq,
    Option.map_some, Option.map_none, List.map_cons, List.map_nil, value_widthChoice, atomElements,
    atomBytes, exprValue]

open Lean Meta Elab Tactic in
/-- The layout expression `e` with every definition above its constructors unfolded. -/
partial def reduceLayoutExpr (e : Lean.Expr) : MetaM Lean.Expr := do
  let reduced ← withTransparency .default (whnf e)
  let arguments ← reduced.getAppArgs.mapM fun argument => do
    if (← whnfR (← inferType argument)).isConstOf ``Spec.Layout.Expr then
      reduceLayoutExpr argument
    else pure argument
  return mkAppN reduced.getAppFn arguments

open Lean Meta Elab Tactic in
/-- Unfolds the layout expression on the left of `exprValue env e = offset` and evaluates it. -/
elab "evaluate_layout" : tactic => do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (type, left, right) := target.eq? | throwError "expected an equation of offsets"
  unless left.isAppOfArity ``exprValue 2 do throwError "expected the value of a layout expression"
  let expression ← reduceLayoutExpr left.appArg!
  let evaluated := mkApp3 (mkConst ``Eq [1]) type (mkApp left.appFn! expression) right
  replaceMainGoal [← goal.change evaluated]
  evalTactic (← `(tactic| simp only [exprValue]))

/-! ### `Launches` -/

section Launches

universe u

variable {α : Type u} {holds : α → Prop} {first : α} {rest : List α} {p q : Prop}

theorem every_skip (trivially : holds first) (others : Every holds rest ↔ q) :
    Every holds (first :: rest) ↔ q :=
  ⟨fun all => others.mp all.2, fun all => ⟨trivially, others.mpr all⟩⟩

theorem every_none (trivially : holds first) (others : Every holds rest) :
    Every holds (first :: rest) :=
  ⟨trivially, others⟩

theorem every_last (this : holds first ↔ p) (others : Every holds rest) :
    Every holds (first :: rest) ↔ p :=
  ⟨fun all => this.mp all.1, fun first_holds => ⟨this.mpr first_holds, others⟩⟩

theorem every_cons (this : holds first ↔ p) (others : Every holds rest ↔ q) :
    Every holds (first :: rest) ↔ p ∧ q :=
  and_congr this others

theorem forall_same {τ : Type} {agrees : τ = τ → Prop} : (∀ same, agrees same) ↔ agrees rfl :=
  ⟨fun all => all rfl, fun this _ => this⟩

theorem forall_extents {agrees : Fin 3 → Prop} : (∀ i, agrees i) ↔ agrees 0 ∧ agrees 1 ∧ agrees 2 :=
  ⟨fun all => ⟨all 0, all 1, all 2⟩, fun ⟨x, y, z⟩ i => by
    match i with
    | 0 => exact x
    | 1 => exact y
    | 2 => exact z⟩

end Launches

/-! A condition of the source has the value `1` or `0`, and is tested against either. -/

theorem value_lt_true (env : SourceEnv) (a b : Expr) : exprValue env (.lt a b) = 1 ↔ exprValue env a < exprValue env b := by
  simp only [exprValue]; split <;> simp_all

theorem value_lt_false (env : SourceEnv) (a b : Expr) : exprValue env (.lt a b) = 0 ↔ ¬exprValue env a < exprValue env b := by
  simp only [exprValue]; split <;> simp_all

theorem value_le_true (env : SourceEnv) (a b : Expr) : exprValue env (.le a b) = 1 ↔ exprValue env a ≤ exprValue env b := by
  simp only [exprValue]; split <;> simp_all

theorem value_le_false (env : SourceEnv) (a b : Expr) : exprValue env (.le a b) = 0 ↔ ¬exprValue env a ≤ exprValue env b := by
  simp only [exprValue]; split <;> simp_all

theorem value_eq_true (env : SourceEnv) (a b : Expr) : exprValue env (.eq a b) = 1 ↔ exprValue env a = exprValue env b := by
  simp only [exprValue]; split <;> simp_all

theorem value_eq_false (env : SourceEnv) (a b : Expr) : exprValue env (.eq a b) = 0 ↔ ¬exprValue env a = exprValue env b := by
  simp only [exprValue]; split <;> simp_all

theorem value_ne_true (env : SourceEnv) (a b : Expr) : exprValue env (.ne a b) = 1 ↔ exprValue env a ≠ exprValue env b := by
  simp only [exprValue]; split <;> simp_all

theorem value_ne_false (env : SourceEnv) (a b : Expr) : exprValue env (.ne a b) = 0 ↔ exprValue env a = exprValue env b := by
  simp only [exprValue]; split <;> simp_all

theorem value_and_true (env : SourceEnv) (a b : Expr) : exprValue env (.and a b) = 1 ↔ ¬exprValue env a = 0 ∧ ¬exprValue env b = 0 := by
  simp only [exprValue]; split <;> simp_all

theorem value_and_false (env : SourceEnv) (a b : Expr) : exprValue env (.and a b) = 0 ↔ ¬(¬exprValue env a = 0 ∧ ¬exprValue env b = 0) := by
  simp only [exprValue]; split <;> simp_all

theorem value_or_true (env : SourceEnv) (a b : Expr) : exprValue env (.or a b) = 1 ↔ ¬exprValue env a = 0 ∨ ¬exprValue env b = 0 := by
  simp only [exprValue]; split <;> simp_all

theorem value_or_false (env : SourceEnv) (a b : Expr) : exprValue env (.or a b) = 0 ↔ ¬(¬exprValue env a = 0 ∨ ¬exprValue env b = 0) := by
  simp only [exprValue]; split <;> simp_all

theorem value_not_true (env : SourceEnv) (a : Expr) : exprValue env (.not a) = 1 ↔ exprValue env a = 0 := by
  simp only [exprValue]; split <;> simp_all

theorem value_not_false (env : SourceEnv) (a : Expr) : exprValue env (.not a) = 0 ↔ ¬exprValue env a = 0 := by
  simp only [exprValue]; split <;> simp_all

theorem value_choice_true (env : SourceEnv) (c a b : Expr) : exprValue env (.ite c a b) = 1 ↔ (¬exprValue env c = 0 → exprValue env a = 1) ∧ (exprValue env c = 0 → exprValue env b = 1) := by
  simp only [exprValue]; split <;> simp_all

theorem value_choice_false (env : SourceEnv) (c a b : Expr) : exprValue env (.ite c a b) = 0 ↔ (¬exprValue env c = 0 → exprValue env a = 0) ∧ (exprValue env c = 0 → exprValue env b = 0) := by
  simp only [exprValue]; split <;> simp_all

theorem value_choice_holds (env : SourceEnv) (c a b : Expr) : ¬exprValue env (.ite c a b) = 0 ↔
    (¬exprValue env c = 0 → ¬exprValue env a = 0) ∧ (exprValue env c = 0 → ¬exprValue env b = 0) := by
  simp only [exprValue]; split <;> simp_all

theorem one_eq_flag (value : Bool) : (1 : ℤ) = (if value = true then 1 else 0) ↔ value = true := by
  cases value <;> simp

theorem value_if (env : SourceEnv) (c a b : Expr) : exprValue env (.ite c a b) =
    if exprValue env c ≠ 0 then exprValue env a else exprValue env b := rfl

theorem value_choice (env : SourceEnv) (c a b : Expr) : exprValue env (.ite c a b) =
    if exprValue env c = 0 then exprValue env b else exprValue env a := by
  simp only [exprValue]; split <;> simp_all

theorem value_lit (env : SourceEnv) (k : ℤ) : exprValue env (.lit k) = k := rfl
theorem value_var (env : SourceEnv) (name : String) : exprValue env (.var name) = env.value name := rfl
theorem value_get (env : SourceEnv) (name : String) (i : Expr) :
    exprValue env (.get (.var name) i) = env.array name (exprValue env i) := rfl
theorem value_add (env : SourceEnv) (a b : Expr) :
    exprValue env (.add a b) = exprValue env a + exprValue env b := rfl
theorem value_sub (env : SourceEnv) (a b : Expr) :
    exprValue env (.sub a b) = exprValue env a - exprValue env b := rfl
theorem value_mul (env : SourceEnv) (a b : Expr) :
    exprValue env (.mul a b) = exprValue env a * exprValue env b := rfl
theorem value_div (env : SourceEnv) (a b : Expr) :
    exprValue env (.div a b) = (exprValue env a).tdiv (exprValue env b) := rfl
theorem value_mod (env : SourceEnv) (a b : Expr) :
    exprValue env (.mod a b) = (exprValue env a).tmod (exprValue env b) := rfl
theorem value_pow (env : SourceEnv) (a b : Expr) :
    exprValue env (.pow a b) = exprValue env a ^ (exprValue env b).toNat := rfl
theorem value_as (env : SourceEnv) (type : ElemType) (a : Expr) :
    exprValue env (.as type a) = exprValue env a := rfl

open Lean Meta Elab Tactic in
/-- The entries of `EveryEntry` one by one, with their layout expressions unfolded. -/
partial def reduceEntries (e : Lean.Expr) : MetaM Lean.Expr := do
  let reduced ← whnf e
  match reduced with
  | .forallE name type _ info =>
    withLocalDecl name info type fun index => do
      mkForallFVars #[index] (← reduceEntries (← instantiateForall reduced #[index]))
  | _ =>
    let some (type, left, right) := reduced.eq? | throwError "expected an equation, found {reduced}"
    let expression ← reduceLayoutExpr left.appArg!
    let left := mkApp left.appFn! expression
    -- a condition stated as `true` is stored as `1`
    let one ← mkNumeral type 1
    let right ← if right.isAppOf ``ite then
        if ← isDefEq right one then pure one else pure right
      else pure right
    return mkApp3 (mkConst ``Eq [1]) type left right

open Lean Meta Elab Tactic in
/-- The conditions of a list of entries, `none` without any, and a proof that they are equivalent to
`Every predicate views`. -/
partial def expandLaunch (predicate views : Lean.Expr) : MetaM (Option Lean.Expr × Lean.Expr) := do
  let views ← whnf views
  if views.isAppOf ``List.nil then return (none, mkConst ``True.intro)
  let entry := views.getAppArgs[0]!
  let first := views.getAppArgs[1]!
  let later := views.getAppArgs[2]!
  let list := #[entry, predicate, first, later]
  let levels := [← getDecLevel entry]
  let (rest, others) ← expandLaunch predicate later
  let agrees ← whnf (mkApp predicate first)
  let trivially := mkConst ``True.intro
  if agrees.isConstOf ``True then
    match rest with
    | none => return (none, mkAppN (mkConst ``every_none levels) (list ++ #[trivially, others]))
    | some conditions => return (conditions,
        mkAppN (mkConst ``every_skip levels) (list ++ #[conditions, trivially, others]))
  let .forallE name (.app _ type) body info := agrees | throwError "unexpected entry {agrees}"
  let same ← mkAppOptM ``forall_same #[type, Lean.Expr.lam name (← mkEq type type) body info]
  let entries ← whnf (body.instantiate1 (← mkEqRefl type))
  let (condition, this) ← do
    let three := mkApp (mkConst ``Fin) (mkNatLit 3)
    let isExtents ← if entries.isForall then isDefEq entries.bindingDomain! three else pure false
    if isExtents then
      let extents := Lean.Expr.lam `i three entries.bindingBody! .default
      let extent (i : Lean.Expr) := do reduceEntries (← instantiateForall entries #[i])
      let x ← extent (← mkNumeral three 0)
      let y ← extent (← mkNumeral three 1)
      let z ← extent (← mkNumeral three 2)
      let split ← mkAppOptM ``forall_extents #[extents]
      pure (mkAnd x (mkAnd y z), ← mkAppM ``Iff.trans #[same, split])
    else pure (← reduceEntries entries, same)
  let this ← mkExpectedTypeHint this (mkIff (mkApp predicate first) condition)
  match rest with
  | none => return (condition,
      mkAppN (mkConst ``every_last levels) (list ++ #[condition, this, others]))
  | some rest => return (mkAnd condition rest,
      mkAppN (mkConst ``every_cons levels) (list ++ #[condition, rest, this, others]))

open Lean Meta Elab Tactic in
/-- Replaces `Launches layout env state input ↔ expected` by `conditions ↔ expected`, the conditions
of the layout in its order. -/
elab "expand_launch" : tactic => withMainContext do
  let mut target ← instantiateMVars (← (← getMainGoal).getType)
  while target.isLet do
    target := target.letBody!.instantiate1 target.letValue!
  let goal ← (← getMainGoal).change target
  let some (launches, expected) := target.iff? | throwError "expected an equivalence"
  let every ← unfoldDefinition launches
  let predicate := every.getAppArgs[1]!
  let (some conditions, proof) ← expandLaunch predicate every.getAppArgs[2]! | throwError "no conditions"
  let remaining ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Iff) conditions expected)
  goal.assign (← mkAppM ``Iff.trans #[proof, remaining])
  replaceMainGoal [remaining.mvarId!]

/-- Both sides of `conditions ↔ expected` as comparisons of integers, in one list. -/
macro "read_conditions" : tactic =>
  `(tactic| simp only [↓value_lt_true, ↓value_lt_false, ↓value_le_true, ↓value_le_false, ↓value_eq_true,
      ↓value_eq_false, ↓value_ne_true, ↓value_ne_false, ↓value_and_true, ↓value_and_false,
      ↓value_or_true, ↓value_or_false, ↓value_not_true, ↓value_not_false, ↓value_choice_true,
      ↓value_choice_false, ↓value_choice_holds, value_if, value_lit, value_var, value_get, value_add, value_sub, value_mul,
      value_div, value_mod, value_pow, value_as, TensorLayout.of, cast_eq, Nat.cast_ofNat, Nat.cast_one,
      Nat.cast_zero, Int.cast_ofNat, Int.cast_one, Int.cast_zero, Nat.cast_add, Nat.cast_mul,
      one_ne_zero, zero_ne_one, imp_false, not_false_eq_true, ne_eq, not_not, implies_true, true_implies,
      and_true, true_and, and_assoc, Classical.em, one_eq_flag,
      decide_eq_true_eq, trigger,
      GridIs, BlockIs, ClusterIs, EndsInMemory, StridesNonnegative, StridesAligned, PointersAligned, Unused,
      AtMostOne, Flag, IntArray, HardwareIs, FastDivisor, FastDivisors, ShapeIs, MapStrides, MapSizes,
      EntriesFrom, zero_add, roundUp, tileCount, addressEnd, problemLength, List.forall_mem_cons,
      List.not_mem_nil, IsEmpty.forall_iff, String.reduceAppend, Int.reducePow, Int.reduceAdd, ite_prop_iff_and,
      add_sub_assoc, Int.reduceSub, forall_const, mul_assoc])

/-- Compares the conditions of a layout with the expected ones, in order. -/
macro "compare_conditions" : tactic =>
  `(tactic| repeat' first
      | exact Iff.rfl
      | exact not_true
      | refine and_congr ?_ ?_
      | refine forall_congr' fun _ => ?_)

/-- Compares the input ranges of a specification, unfolded, with the expected ones, in order. -/
macro "compare_ranges" : tactic =>
  `(tactic| repeat' first
      | exact Iff.rfl
      | refine and_congr ?_ ?_
      | refine forall_congr' fun _ => ?_
      | norm_num [Spec.Numerics.sigmaRange])

/-- Turns the truncating division of natural numbers into the division of integers. -/
macro "natural_division" : tactic =>
  `(tactic| (simp only [← Nat.cast_mul, ← Int.ofNat_tdiv, ← Int.ofNat_tmod]; push_cast))

/-- Reads one entry off a shape, one index at a time. -/
macro "read_entry" : tactic =>
  `(tactic| ((repeat refine (entryAt?_dim _ _ _).trans ?_); exact rfl))

/-- Reduces `Places` for a view found in the layout to the equation of its offset. -/
macro "place_entry" : tactic =>
  `(tactic| (refine places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl rfl rfl rfl ?_
             evaluate_layout))

/-- `reads_at n` proves `Reads` with the tensor at position `n` of the inputs. -/
macro "reads_at " position:num : tactic =>
  `(tactic| (refine reads_of $position rfl ?_; place_entry))

/-- `writes_at n` proves `Writes` with the tensor at position `n` of the outputs. -/
macro "writes_at " position:num : tactic =>
  `(tactic| (refine writes_of $position rfl ?_; place_entry))

/-- `writes_at n scaled by same` proves `Writes` for an output with a magnitude, given that the
specification's is the expected one. -/
macro "writes_at " position:num " scaled " "by " same:term : tactic =>
  `(tactic| (refine writes_of $position rfl ?_
             refine places_scaled_of rfl rfl (by read_entry) (by read_entry) (by read_entry)
               (by read_entry) rfl rfl rfl $same rfl ?_
             evaluate_layout))

open Lean Meta Elab Tactic in
/-- An optional list of layout expressions, each evaluated. -/
def evaluateList (env list : Lean.Expr) : MetaM Lean.Expr := do
  let integer := mkConst ``Int
  let integers := mkApp (mkConst ``List [0]) integer
  let given ← whnf list
  if given.isAppOf ``Option.none then return mkApp (mkConst ``Option.none [0]) integers
  let mut rest ← whnf given.appArg!
  let mut values := #[]
  while rest.isAppOfArity ``List.cons 3 do
    values := values.push (mkApp2 (mkConst ``exprValue) env (← reduceLayoutExpr rest.getAppArgs[1]!))
    rest ← whnf rest.getAppArgs[2]!
  let evaluated := values.foldr (fun value tail => mkApp3 (mkConst ``List.cons [0]) integer value tail)
    (mkApp (mkConst ``List.nil [0]) integer)
  return mkApp2 (mkConst ``Option.some [0]) integers evaluated

open Lean Meta Elab Tactic in
/-- Unfolds the storage of a view on the left of `storageOf env view = expected` and evaluates it. -/
elab "evaluate_storage" : tactic => withMainContext do
  let goal ← getMainGoal
  let target ← instantiateMVars (← goal.getType)
  let some (type, left, right) := target.eq? | throwError "expected an equation of storages"
  let arguments := left.getAppArgs
  let env := arguments[1]!
  let field (name : Name) := do whnf (← mkAppM name #[arguments[2]!])
  let integer := mkConst ``Int
  let tolerance ← field ``TensorLayout.tolerance
  let box ← evaluateList env (← field ``TensorLayout.box)
  let extent ← evaluateList env (← field ``TensorLayout.extent)
  let swizzle ← do
    let given ← field ``TensorLayout.swizzle
    if given.isAppOf ``Option.none then pure (mkApp (mkConst ``Option.none [0]) integer)
    else pure (mkApp2 (mkConst ``Option.some [0]) integer
      (mkApp2 (mkConst ``exprValue) env (← reduceLayoutExpr given.appArg!)))
  let allocated ← do
    let pairs ← mkAppM ``Prod #[integer, integer]
    let given ← field ``TensorLayout.allocated
    if given.isAppOf ``Option.none then pure (mkApp (mkConst ``Option.none [0]) pairs)
    else
      let memory ← whnf given.appArg!
      let value (e : Lean.Expr) := do return mkApp2 (mkConst ``exprValue) env (← reduceLayoutExpr e)
      mkAppM ``Option.some #[← mkAppM ``Prod.mk #[← value memory.getAppArgs[2]!,
        ← value memory.getAppArgs[3]!]]
  let workspace ← field ``TensorLayout.workspace
  let evaluated := mkAppN (mkConst ``Storage.mk) #[tolerance, box, swizzle, extent, allocated, workspace]
  replaceMainGoal [← goal.change (mkApp3 (mkConst ``Eq [1]) type evaluated right)]
  evalTactic (← `(tactic| try simp only [value_choice, ↓value_or_false, ↓value_and_false,
    ↓value_not_false, ↓value_le_false, ↓value_lt_false, ↓value_eq_false, ↓value_ne_false, value_lit, value_var, value_get,
    value_add, value_sub, value_mul, value_div, value_mod, value_as]))
  evalTactic (← `(tactic| try simp only [exprValue]))

/-- `reads_map_at n box_rows same` proves `Reads` for a tensor read through a map with `atomStorage`,
given the rows of its box. -/
macro "reads_map_at " position:num " box_rows " rows:term : tactic =>
  `(tactic| (refine reads_of $position rfl (places_of rfl (by read_entry) (by read_entry) (by read_entry)
               (atomStorage_of rfl rfl rfl rfl rfl rfl rfl $rows) rfl rfl rfl rfl ?_)
             evaluate_layout))

/-- `derives_at n` proves `Derives` with the entry at position `n` of the inputs. -/
macro "derives_at " position:num : tactic =>
  `(tactic| (refine derives_of $position rfl rfl (by read_entry) (by read_entry) rfl rfl ?_
             evaluate_layout))

/-- `stores_at n` proves `Stores` with the entry at position `n` of the outputs. -/
macro "stores_at " position:num : tactic =>
  `(tactic| (refine stores_of $position rfl rfl (by read_entry) (by read_entry) rfl rfl ?_
             evaluate_layout))

/-- `passes_at n` proves `Passes` with the scalar at position `n` of the inputs. -/
macro "passes_at " position:num : tactic =>
  `(tactic| exact passes_of $position rfl rfl rfl rfl rfl)

end AMDGPU.Shared
