import AMDGPU.Symbolic.SymTerm

/-!
Terms read as the mathematics the kernel computes. The compiler builds `exp`, `log` and division from
several instructions, and `Term.readMath` puts one `MathOp` in their place. The sequences are those
of AITER's FlashAttention kernels on gfx950 and gfx942:

* `v_mul_f32` by `0x3fb8aa3b` and `v_exp_f32`. A mask can put `-∞` in place of the product.
* `v_cmp_gt_f32` with `0x00800000`, `v_ldexp_f32` by 32 below it, `v_log_f32`, `v_sub_f32` of 32, an
  optional `v_fmac_f32` by `0x3fb8aa3b`, and `v_mul_f32` by `0x3f317218`.
* `v_div_scale_f32` to `v_div_fixup_f32` around `v_rcp_f32`.

Every replacement has the bits of the instructions it stands for, `Term.eval_readMath`.
-/

namespace AMDGPU.Symbolic

namespace Term

/-- The term in the lanes where none of `known` is 0: a choice by one of them is its first branch. A
masked write leaves such a choice, and an operation under the same mask reads only that branch. -/
def unmask (known : List Term) : Term → Term
  | .ref id => .ref id
  | .app0 op => .app0 op
  | .app1 (.lanes op) a => .app1 (.lanes op) (a.unmask known)
  | .app1 op a => .app1 op (a.unmask [])
  | .app2 (.lanes op) a b => .app2 (.lanes op) (a.unmask known) (b.unmask known)
  | .app2 op a b => .app2 op (a.unmask []) (b.unmask [])
  | .app3 (.lanes .select) c a b =>
    if known.any fun c' => decide (c' = c) then a.unmask known
    else .app3 (.lanes .select) (c.unmask known) (a.unmask (c :: known)) (b.unmask known)
  | .app3 (.lanes op) a b c =>
    .app3 (.lanes op) (a.unmask known) (b.unmask known) (c.unmask known)
  | .app3 op a b c => .app3 op (a.unmask []) (b.unmask []) (c.unmask [])
  | .app4 (.lanes op) a b c d =>
    .app4 (.lanes op) (a.unmask known) (b.unmask known) (c.unmask known) (d.unmask known)
  | .app4 op a b c d => .app4 op (a.unmask []) (b.unmask []) (c.unmask []) (d.unmask [])

def isConst (value : Nat) : Term → Bool
  | .app0 (.const value') => value.beq value'
  | _ => false

/-- `x` where the term is `x * log₂ e`, and whether it contains such a product. Zero and the
infinities are their own multiples. -/
def log2eMultiple (target : AMDGPU.Target) : Term → Option (Term × Bool)
  | .app2 (.lanes (.fmul target')) a x =>
    if a.isConst 0x3fb8aa3b && decide (target' = target) then some (x, true) else none
  | .app3 (.lanes .select) c a b =>
    match a.log2eMultiple target, b.log2eMultiple target with
    | some (x, p), some (y, q) => some (.app3 (.lanes .select) c x y, p || q)
    | _, _ => none
  | .app0 (.const value) =>
    if value.beq 0 || value.beq 0xff800000 || value.beq 0x7f800000 then
      some (.app0 (.const value), false)
    else none
  | _ => none

section

variable (target : AMDGPU.Target)

/-- `log2Sequence` as the step builds it. -/
def log2Term (x : Term) : Term :=
  let small : Term := .app2 (.lanes (.vcmp .gtF32)) (.app0 (.const 0x00800000)) x
  .app2 (.lanes (.fadd target))
    (.app1 (.lanes (.approx target .log)) (.app2 (.lanes (.fop2 target .ldexp)) x
      (.app3 (.lanes .select) small (.app0 (.const 32)) (.app0 (.const 0)))))
    (.app1 (.lanes (.neg target))
      (.app3 (.lanes .select) small (.app0 (.const 0x42000000)) (.app0 (.const 0))))

/-- `quotientSequence` as the step builds it. -/
def quotientTerm (x y : Term) : Term :=
  let scaledY : Term := .app3 (.lanes (.divScale target)) y y x
  let scaledX : Term := .app3 (.lanes (.divScale target)) x y x
  let minusY : Term := .app1 (.lanes (.neg target)) scaledY
  let estimate : Term := .app1 (.lanes (.approx target .rcp)) scaledY
  let reciprocal : Term := .app3 (.lanes (.ffma target))
    (.app3 (.lanes (.ffma target)) minusY estimate (.app0 (.const 0x3f800000))) estimate estimate
  let quotient : Term := .app2 (.lanes (.fmul target)) scaledX reciprocal
  let refined : Term := .app3 (.lanes (.ffma target))
    (.app3 (.lanes (.ffma target)) minusY quotient scaledX) reciprocal quotient
  .app3 (.lanes (.divFixup target))
    (.app4 (.lanes (.divFmas target)) (.app3 (.lanes (.divScaled target)) x y x)
      (.app3 (.lanes (.ffma target)) minusY refined scaledX) reciprocal refined) y x

end

/-- The operand of the `v_ldexp_f32` below a sum with a logarithm. -/
def scaledOperand : Term → Option (AMDGPU.Target × Term)
  | .app2 _ (.app1 (.lanes (.approx target .log)) (.app2 _ x _)) _ => some (target, x)
  | _ => none

/-- A product with `ln 2`, given by the other factor. -/
def timesLn2 (target : AMDGPU.Target) : Term → Option Term
  | .app1 (.lanes (.math target' .log2)) x =>
    if target' = target then some (.app1 (.lanes (.math target .log)) x) else none
  | .app3 (.lanes (.ffma target₁)) a m (.app1 (.lanes (.math target₂ .log2)) x) =>
    if a.isConst 0x3fb8aa3b && decide (target₁ = target ∧ target₂ = target) then
      some (.app2 (.lanes (.math target .logAdd)) x m)
    else none
  | _ => none

/-- One function in place of the instructions at the root of a term. -/
def readRoot (term : Term) : Term :=
  match term with
  | .app1 (.lanes (.approx target .exp)) a =>
    match a.log2eMultiple target with
    | some (x, true) => .app1 (.lanes (.math target .exp)) x
    | _ => term
  | .app2 (.lanes (.fadd _)) _ _ =>
    match term.scaledOperand with
    | some (target, x) =>
      if term = log2Term target x then .app1 (.lanes (.math target .log2)) x else term
    | none => term
  | .app2 (.lanes (.fmul target)) a b =>
    if a.isConst 0x3f317218 then (b.timesLn2 target).getD term else term
  | .app3 (.lanes (.divFixup target)) _ y x =>
    if term = quotientTerm target x y then .app2 (.lanes (.math target .quotient)) x y else term
  -- A mask that was written and read back is the comparison itself.
  | .app1 (.lanes .nonzero) (.app2 (.lanes (.vcmp op)) a b) => .app2 (.lanes (.vcmp op)) a b
  | .app1 (.lanes .nonzero) (.app3 (.lanes (.divScaled target)) a b c) =>
    .app3 (.lanes (.divScaled target)) a b c
  | _ => term

/-- `readRoot` at every node, operands first. -/
def readNodes : Term → Term
  | .ref id => .ref id
  | .app0 op => .app0 op
  | .app1 op a => readRoot (.app1 op a.readNodes)
  | .app2 op a b => readRoot (.app2 op a.readNodes b.readNodes)
  | .app3 op a b c => readRoot (.app3 op a.readNodes b.readNodes c.readNodes)
  | .app4 op a b c d => readRoot (.app4 op a.readNodes b.readNodes c.readNodes d.readNodes)

/-- The term with one function for each compiled sequence. -/
def readMath (term : Term) : Term := (term.unmask []).readNodes

end Term

/-- The tree below a node to a given depth. It ends at the nodes `cut`, so that a subterm which
occurs at several depths has one form. Operations without operands are always shown. -/
def Graph.termTo (G : Graph) (cut : List Id) (depth : Nat) (id : Id) : Term :=
  match depth, G.get id with
  | _, some ⟨op, []⟩ => .app0 op
  | depth + 1, some ⟨op, args⟩ =>
    if cut.any id.beq then .ref id
    else match args with
    | [a] => .app1 op (G.termTo cut depth a)
    | [a, b] => .app2 op (G.termTo cut depth a) (G.termTo cut depth b)
    | [a, b, c] => .app3 op (G.termTo cut depth a) (G.termTo cut depth b) (G.termTo cut depth c)
    | [a, b, c, d] =>
      .app4 op (G.termTo cut depth a) (G.termTo cut depth b) (G.termTo cut depth c)
        (G.termTo cut depth d)
    | _ => .ref id
  | _, _ => .ref id

/-- Nodes where a tree has to end for `readMath` to compare subterms: the operands of the logarithms and
the denominators, which occur at several depths, and the mask bits. -/
def Graph.mathCuts (G : Graph) : List Id :=
  (List.range G.size).filterMap fun id =>
    match G.get id with
    | some ⟨.lanes (.fop2 _ .ldexp), [x, _]⟩ => some x
    | some ⟨.lanes (.divFixup _), [_, y, _]⟩ => some y
    | some ⟨.laneBit, _⟩ => some id
    | _ => none

/-- Whether a term still has a step of a compiled exponential, logarithm or quotient. -/
def Term.hasSteps : Term → Bool
  | .ref _ | .app0 _ => false
  | .app1 op a => step op || a.hasSteps
  | .app2 op a b => step op || a.hasSteps || b.hasSteps
  | .app3 op a b c => step op || a.hasSteps || b.hasSteps || c.hasSteps
  | .app4 op a b c d => step op || a.hasSteps || b.hasSteps || c.hasSteps || d.hasSteps
where
  step : Op → Bool
    | .lanes op => match op with
      | .approx .. | .fop2 _ .ldexp | .divScale _ | .divScaled _ | .divFmas _ | .divFixup _ => true
      | .flushScale _ | .flushScaled _ | .flushFmas _ | .flushed _ .divFixup | .flushed _ (.two .ldexp _) => true
      | _ => false
    | _ => false

/-- Whether a register write is one function of mathematics, below the choice of the active lanes. -/
def Term.writesMath (op : MathOp) (term : Term) : Bool :=
  !term.hasSteps && match term with
    | .app3 (.lanes .select) _ (.app1 (.lanes (.math _ op')) _) _
    | .app3 (.lanes .select) _ (.app2 (.lanes (.math _ op')) _ _) _ => op' == op
    | _ => false

end AMDGPU.Symbolic
