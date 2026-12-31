import AMDGPU.Symbolic.SymTerm

/-!
Signed division by a power of two as the compiler emits it in AITER's FlashAttention kernels on gfx950
and gfx942:

* `s_ashr_i32 t, x, 31`, `s_lshr_b32 t, t, 32 - k`, `s_add_i32 t, x, t` add `2 ^ k - 1` to a negative `x`,
* `s_ashr_i32 q, t, k` is the quotient,
* `s_and_b32 t, t, -2 ^ k`, `s_sub_i32 r, x, t` is the remainder.

`Term.readDivision` puts one division in their place. Every replacement has the bits of the instructions
it stands for, `Term.eval_readDivision`.
-/

namespace AMDGPU.Symbolic

namespace Term

/-- `2 ^ k - 1` where `x` is negative, else 0. -/
def biasTerm (k : Nat) (x : Term) : Term :=
  .app2 (.lanes (.bin .shr)) (.app2 (.lanes (.bin .sar)) x (.app0 (.const 31)))
    (.app0 (.const (32 - k)))

def addTerm (a b : Term) : Term := .app2 (.lanes (.bin .add)) a b

/-- The operand of a bias term. -/
def biased? : Term → Option Term
  | .app2 (.lanes (.bin .shr)) (.app2 (.lanes (.bin .sar)) x _) _ => some x
  | _ => none

/-- The `x` of a sum `x + biasTerm k x`. The simplifier moves the constant of an `x` that is itself a sum to
the end. -/
def dividend? (k : Nat) (sum : Term) : Option Term :=
  match sum with
  | .app2 (.lanes (.bin .add)) a b =>
    let whole := match b.biased? with
      | some x => if a = x ∧ b = biasTerm k x then some x else none
      | none => none
    match whole, a with
    | some x, _ => some x
    | none, .app2 (.lanes (.bin .add)) y bias =>
      if bias = biasTerm k (addTerm y b) then some (addTerm y b) else none
    | none, _ => none
  | _ => none

/-- The `k` with `value = 2 ^ 32 - 2 ^ k`. -/
def highMask? (value : Nat) : Option Nat :=
  let k := (2 ^ 32 - value).log2
  if 0 < k ∧ k < 31 ∧ value = 2 ^ 32 - 2 ^ k then some k else none

def divideTerm (op : DivOp) (x : Term) (k : Nat) : Term :=
  .app2 (.lanes (.divide op)) x (.app0 (.const (2 ^ k)))

/-- A division in place of the instructions at the root of a term. -/
def divisionRoot (term : Term) : Term :=
  match term with
  | .app2 (.lanes (.bin .sar)) sum (.app0 (.const k)) =>
    if 0 < k ∧ k < 31 then
      match dividend? k sum with
      | some x => divideTerm .quotient x k
      | none => term
    else term
  | .app2 (.lanes (.bin .sub)) x (.app2 (.lanes (.bin .and)) sum (.app0 (.const mask))) =>
    match highMask? mask with
    | some k => if dividend? k sum = some x then divideTerm .remainder x k else term
    | none => term
  | _ => term

/-- `divisionRoot` at every node, operands first. -/
def readDivision : Term → Term
  | .ref id => .ref id
  | .app0 op => .app0 op
  | .app1 op a => .app1 op a.readDivision
  | .app2 op a b => divisionRoot (.app2 op a.readDivision b.readDivision)
  | .app3 op a b c => .app3 op a.readDivision b.readDivision c.readDivision
  | .app4 op a b c d => .app4 op a.readDivision b.readDivision c.readDivision d.readDivision

end Term

end AMDGPU.Symbolic
