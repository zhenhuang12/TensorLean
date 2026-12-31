import AMDGPU.Symbolic.ReadExp
import AMDGPU.Symbolic.Run
import AMDGPU.Symbolic.Replay.Code.AttnFwd950

/-!
Expected reading of compiled exponentials, logarithms and quotients: it keeps every bit, it recognises
the compiled forms for any operand, and it finds all of them in a captured kernel.
-/

namespace AMDGPU.Symbolic.Contracts

/-- Reading a term as mathematics keeps its bits in every lane. -/
def ReadMathExpected : Prop := ∀ (env : Env) (refs : Id → LaneWord) (term : Term),
  term.readMath.eval env refs = term.eval env refs

/-- The compiled forms of both targets for an operand that is a node. -/
def CompiledFormsExpected : Prop := ∀ (target : AMDGPU.Target) (x y m : Id),
  let log2 : Term := Term.log2Term target (.ref x)
  (Term.app1 (.lanes (.approx target .exp))
      (.app2 (.lanes (.fmul target)) (.app0 (.const 0x3fb8aa3b)) (.ref x))).readMath =
    .app1 (.lanes (.math target .exp)) (.ref x) ∧
  log2.readMath = .app1 (.lanes (.math target .log2)) (.ref x) ∧
  (Term.app2 (.lanes (.fmul target)) (.app0 (.const 0x3f317218)) log2).readMath =
    .app1 (.lanes (.math target .log)) (.ref x) ∧
  (Term.app2 (.lanes (.fmul target)) (.app0 (.const 0x3f317218))
      (.app3 (.lanes (.ffma target)) (.app0 (.const 0x3fb8aa3b)) (.ref m) log2)).readMath =
    .app2 (.lanes (.math target .logAdd)) (.ref x) (.ref m) ∧
  (Term.quotientTerm target (.ref x) (.ref y)).readMath =
    .app2 (.lanes (.math target .quotient)) (.ref x) (.ref y)

/-- `2 ^ x` alone is no exponential to base `e`. -/
def ExpBaseRejected : Prop := ∀ (target : AMDGPU.Target) (x : Id),
  (Term.app1 (.lanes (.approx target .exp)) (.ref x)).readMath =
    .app1 (.lanes (.approx target .exp)) (.ref x)

/-- In the captured gfx950 `attn_fwd`, run to its end, every register write with a `v_exp_f32` is one
`e ^ x`, every write with a product by `ln 2` is one `ln x + m`, every write with a `v_div_fixup_f32` is
one quotient, and no step of these sequences is left over. -/
def CapturedMathExpected : Prop := ∃ last events,
  run Replay.AttnFwd950.code [] 5000 [false, false] { regs := .launch [], pc := 64 } =
    .ok (last, events) ∧ last.finished = true ∧
  let G := last.regs.graph
  let reads (id : Id) : Term := (G.termTo G.mathCuts 28 id).readMath
  ∀ id mask value old, G.get id = some ⟨.lanes .select, [mask, value, old]⟩ →
    (∀ target args, G.get value = some ⟨.lanes (.approx target .exp), args⟩ →
      (reads id).writesMath .exp = true) ∧
    (∀ target a b, G.get value = some ⟨.lanes (.fmul target), [a, b]⟩ →
      G.const? a = some 0x3f317218 ∨ G.const? b = some 0x3f317218 →
        (reads id).writesMath .logAdd = true) ∧
    (∀ target args, G.get value = some ⟨.lanes (.divFixup target), args⟩ →
      (reads id).writesMath .quotient = true)

end AMDGPU.Symbolic.Contracts
