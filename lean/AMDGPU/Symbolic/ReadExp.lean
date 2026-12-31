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

/-- The first two operands may change places. -/
def Op.commutes : Op → Bool
  | .lanes .fadd | .lanes .fmul | .lanes .ffma => true
  | _ => false

namespace Term

/-- The same term up to the order of operands that commute. -/
def same : Term → Term → Bool
  | .ref a, .ref b => a.beq b
  | .app0 op, .app0 op' => op = op'
  | .app1 op a, .app1 op' a' => op = op' && a.same a'
  | .app2 op a b, .app2 op' a' b' =>
    op = op' && ((a.same a' && b.same b') || (op.commutes && a.same b' && b.same a'))
  | .app3 op a b c, .app3 op' a' b' c' =>
    op = op' && c.same c' && ((a.same a' && b.same b') || (op.commutes && a.same b' && b.same a'))
  | .app4 op a b c d, .app4 op' a' b' c' d' =>
    op = op' && a.same a' && b.same b' && c.same c' && d.same d'
  | _, _ => false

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
    if known.any c.same then a.unmask known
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
def log2eMultiple : Term → Option (Term × Bool)
  | .app2 (.lanes .fmul) a b =>
    if a.isConst 0x3fb8aa3b then some (b, true) else if b.isConst 0x3fb8aa3b then some (a, true)
    else none
  | .app3 (.lanes .select) c a b =>
    match a.log2eMultiple, b.log2eMultiple with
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
  .app2 (.lanes .fadd)
    (.app1 (.lanes (.approx target .log)) (.app2 (.lanes (.fop2 .ldexp)) x
      (.app3 (.lanes .select) small (.app0 (.const 32)) (.app0 (.const 0)))))
    (.app1 (.lanes .neg)
      (.app3 (.lanes .select) small (.app0 (.const 0x42000000)) (.app0 (.const 0))))

/-- `quotientSequence` as the step builds it. -/
def quotientTerm (x y : Term) : Term :=
  let scaledY : Term := .app3 (.lanes (.divScale target)) y y x
  let scaledX : Term := .app3 (.lanes (.divScale target)) x y x
  let minusY : Term := .app1 (.lanes .neg) scaledY
  let estimate : Term := .app1 (.lanes (.approx target .rcp)) scaledY
  let reciprocal : Term := .app3 (.lanes .ffma)
    (.app3 (.lanes .ffma) minusY estimate (.app0 (.const 0x3f800000))) estimate estimate
  let quotient : Term := .app2 (.lanes .fmul) scaledX reciprocal
  let refined : Term := .app3 (.lanes .ffma)
    (.app3 (.lanes .ffma) minusY quotient scaledX) reciprocal quotient
  .app3 (.lanes (.divFixup target))
    (.app4 (.lanes (.divFmas target)) (.app3 (.lanes (.divScaled target)) x y x)
      (.app3 (.lanes .ffma) minusY refined scaledX) reciprocal refined) y x

end

/-- The operand of the last `v_ldexp_f32` below a sum. -/
def scaledOperand : Term → Option (AMDGPU.Target × Term)
  | .app2 _ (.app1 (.lanes (.approx target .log)) (.app2 _ x _)) _ => some (target, x)
  | .app2 _ _ (.app1 (.lanes (.approx target .log)) (.app2 _ x _)) => some (target, x)
  | _ => none

/-- A product with `ln 2`, given by the other factor. -/
def timesLn2 : Term → Option Term
  | .app1 (.lanes (.math target .log2)) x => some (.app1 (.lanes (.math target .log)) x)
  | .app3 (.lanes .ffma) a b (.app1 (.lanes (.math target .log2)) x) =>
    if a.isConst 0x3fb8aa3b then some (.app2 (.lanes (.math target .logAdd)) x b)
    else if b.isConst 0x3fb8aa3b then some (.app2 (.lanes (.math target .logAdd)) x a)
    else none
  | _ => none

/-- One function in place of the instructions at the root of a term. -/
def readRoot (term : Term) : Term :=
  match term with
  | .app1 (.lanes (.approx target .exp)) a =>
    match a.log2eMultiple with
    | some (x, true) => .app1 (.lanes (.math target .exp)) x
    | _ => term
  | .app2 (.lanes .fadd) _ _ =>
    match term.scaledOperand with
    | some (target, x) =>
      if term.same (log2Term target x) then .app1 (.lanes (.math target .log2)) x else term
    | none => term
  | .app2 (.lanes .fmul) a b =>
    if a.isConst 0x3f317218 then b.timesLn2.getD term
    else if b.isConst 0x3f317218 then a.timesLn2.getD term
    else term
  | .app3 (.lanes (.divFixup target)) _ y x =>
    if term.same (quotientTerm target x y) then .app2 (.lanes (.math target .quotient)) x y else term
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

/-- The tree below a node, which ends at the nodes `cut` and at a given depth. -/
def Graph.termTo (G : Graph) (cut : List Id) : (depth : Nat) → Id → Term
  | 0, id => .ref id
  | depth + 1, id =>
    if cut.any id.beq then .ref id
    else match G.get id with
    | some ⟨op, []⟩ => .app0 op
    | some ⟨op, [a]⟩ => .app1 op (G.termTo cut depth a)
    | some ⟨op, [a, b]⟩ => .app2 op (G.termTo cut depth a) (G.termTo cut depth b)
    | some ⟨op, [a, b, c]⟩ =>
      .app3 op (G.termTo cut depth a) (G.termTo cut depth b) (G.termTo cut depth c)
    | some ⟨op, [a, b, c, d]⟩ =>
      .app4 op (G.termTo cut depth a) (G.termTo cut depth b) (G.termTo cut depth c)
        (G.termTo cut depth d)
    | _ => .ref id

end AMDGPU.Symbolic
