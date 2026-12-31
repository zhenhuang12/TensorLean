import AMDGPU.Lowering.Shared.KernelLayout
import Mathlib.Tactic.Ring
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

theorem entryAt?_dim {α : Type} {size : ℕ} {rest : Fin size → Shape}
    (x : (Shape.dim size rest).Tensor α) (i : Fin size) (index : List ℕ) :
    entryAt? (.dim size rest) x (i.val :: index) = entryAt? (rest i) (x i) index := by
  simp [entryAt?]

theorem places_of {T β : Type} {env : SourceEnv} {view : TensorLayout T} {values : T}
    {index : List ℕ} {value : β} {base offset : ℤ} {offsets : view.shape.Tensor Expr}
    {baseExpr offsetExpr : Expr} {entry : view.α}
    (hasOffsets : view.f_layout = some offsets)
    (baseEntry : entryAt? view.shape view.var index = some baseExpr)
    (offsetEntry : entryAt? view.shape offsets index = some offsetExpr)
    (valueEntry : entryAt? view.shape (view.tensor values) index = some entry)
    (same : view.α = β) (valueEq : cast same entry = value)
    (baseEq : exprValue env baseExpr = base) (offsetEq : exprValue env offsetExpr = offset) :
    Places env view values index value base offset := by
  refine ⟨?_, ?_, same, ?_⟩
  · rw [baseAt, baseEntry, Option.map_some, baseEq]
  · rw [offsetAt, hasOffsets, Option.bind_some, offsetEntry, Option.map_some, offsetEq]
  · rw [valueEntry, Option.map_some, valueEq]

theorem reads_of {State In Out β : Type} {layout : Spec.Layout State In Out} {env : SourceEnv}
    {state : State} {input : In} {index : List ℕ} {value : β} {base offset : ℤ} (position : ℕ)
    {view : TensorLayout (State × In)} (found : layout.inputs[position]? = some view)
    (places : Places env view (state, input) index value base offset) :
    Reads layout env state input index value base offset :=
  ⟨view, List.mem_of_getElem? found, places⟩

theorem writes_of {State In Out β : Type} {layout : Spec.Layout State In Out} {env : SourceEnv}
    {outcome : Outcome State In Out} {index : List ℕ} {value : β} {base offset : ℤ} (position : ℕ)
    {view : TensorLayout (Outcome State In Out)} (found : layout.outputs[position]? = some view)
    (places : Places env view outcome index value base offset) :
    Writes layout env outcome index value base offset :=
  ⟨view, List.mem_of_getElem? found, places⟩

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

/-- Turns the truncating division of natural numbers into the division of integers. -/
macro "natural_division" : tactic =>
  `(tactic| (simp only [← Nat.cast_mul, ← Int.ofNat_tdiv, ← Int.ofNat_tmod]; push_cast))

/-- Reads one entry off a shape, one index at a time. -/
macro "read_entry" : tactic =>
  `(tactic| ((repeat refine (entryAt?_dim _ _ _).trans ?_); exact rfl))

/-- Reduces `Places` for a view found in the layout to the equation of its offset. -/
macro "place_entry" : tactic =>
  `(tactic| (refine places_of rfl (by read_entry) (by read_entry) (by read_entry) rfl rfl rfl ?_
             evaluate_layout))

/-- `reads_at n` proves `Reads` with the tensor at position `n` of the inputs. -/
macro "reads_at " position:num : tactic =>
  `(tactic| (refine reads_of $position rfl ?_; place_entry))

/-- `writes_at n` proves `Writes` with the tensor at position `n` of the outputs. -/
macro "writes_at " position:num : tactic =>
  `(tactic| (refine writes_of $position rfl ?_; place_entry))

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
