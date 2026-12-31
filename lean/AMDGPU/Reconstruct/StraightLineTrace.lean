import AMDGPU.Reconstruct.StraightLineValue

/-!
A run of one wave through a fixed instruction list, with named register reads and the
`straight_line` tactic that evaluates them. The state after a step is never expanded. The kernel
only evaluates which instruction wrote a register last.
-/

namespace AMDGPU.StraightLine

/-- One wave that starts at `first` and executes `steps` with a full `EXEC`. -/
structure Trace (Group : Type) (waves : Nat) where
  plan : Plan Group waves
  group : Group
  first : Point
  steps : List Step
  full : first.regs.Full
  keepsExec : steps.all (fun step =>
    !(step.1.definedS.contains execReg || step.1.definedS.contains (execReg + 1))) = true
  straight : steps.all (·.1.straight) = true := by decide +kernel

/-- One past the last of the first `n` steps that satisfies `writes`, or 0. -/
def lastWriter (writes : Instr → Bool) (steps : List Step) : Nat → Nat
  | 0 => 0
  | n + 1 => if steps[n]?.any (writes ·.1) then n + 1 else lastWriter writes steps n

/-- No step from `k` to `n` satisfies `writes`. -/
def quiet (writes : Instr → Bool) (steps : List Step) (k n : Nat) : Bool :=
  decide (k ≤ n) && ((steps.take n).drop k).all fun step => !writes step.1

namespace Trace

variable {Group : Type} {waves : Nat} (T : Trace Group waves)

def point (n : Nat) : Point := pointAt T.plan T.group T.steps T.first n

def memory (n : Nat) : Space → Memory := T.plan.view T.group (T.point n).interval

def reads (n : Nat) : Reads := (T.point n).regs.reads (T.memory n)

/-- Scalar register `reg` before step `n`. -/
def s (n : Nat) (reg : SReg) : Word := (T.point n).regs.sgpr reg
/-- Scalar pair from register `low` before step `n`. -/
def q (n : Nat) (low : SReg) : BitVec 64 := (T.point n).regs.pair low
/-- `SCC` before step `n`. -/
def c (n : Nat) : Bool := (T.point n).regs.scc
/-- One lane of vector register `reg` before step `n`. -/
def v (n : Nat) (reg : VReg) (lane : Fin 64) : Word := ((T.point n).regs.vgpr reg)[lane]

theorem reads_s (n : Nat) (reg : SReg) : (T.reads n).s reg = T.s n reg := rfl
theorem reads_q (n : Nat) (reg : SReg) : (T.reads n).q reg = T.q n reg := rfl
theorem reads_c (n : Nat) : (T.reads n).c = T.c n := rfl
theorem reads_v (n : Nat) (reg : VReg) (lane : Fin 64) : (T.reads n).v reg lane = T.v n reg lane :=
  rfl
theorem reads_global (n : Nat) : (T.reads n).memory .global = T.plan.globalStart := rfl
theorem reads_lds (n : Nat) :
    (T.reads n).memory .lds = T.plan.ldsAt T.group (T.point n).interval := rfl

theorem point_succ {n : Nat} {step : Step} (found : T.steps[n]? = some step) :
    T.point (n + 1) = advance T.plan T.group (T.point n) step := pointAt_succ _ _ found

theorem straight_at {n : Nat} {step : Step} (found : T.steps[n]? = some step) :
    step.1.straight = true :=
  List.all_eq_true.mp T.straight step (List.mem_iff_getElem?.mpr ⟨n, found⟩)

/-- What no step from `k` to `n` changes is the same at both points. -/
theorem same_of_quiet {α : Type} (read : Point → α) {writes : Instr → Bool}
    (keep : ∀ x step, step.1.straight = true → writes step.1 = false → read (advance T.plan T.group x step) = read x)
    {k n : Nat} (h : quiet writes T.steps k n = true) : read (T.point n) = read (T.point k) := by
  simp only [quiet, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨le, h⟩ := h
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  replace h : ∀ j, k ≤ j → j < k + d → ∀ step, T.steps[j]? = some step →
      writes step.1 = false := by
    intro j low high step found
    have := List.all_eq_true.mp h step (List.mem_iff_getElem?.mpr ⟨j - k, by
      simp [List.getElem?_drop, Nat.add_sub_cancel' low, high, found]⟩)
    simpa using this
  clear le
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [← ih fun j low high => h j low (by omega)]
    cases found : T.steps[k + d]? with
    | none =>
      have : T.point (k + (d + 1)) = T.point (k + d) := by
        simp [Trace.point, pointAt, ← Nat.add_assoc, List.take_add_one, found]
      rw [this]
    | some step =>
      rw [← Nat.add_assoc, T.point_succ found]
      exact keep _ _ (T.straight_at found) (h (k + d) (by omega) (by omega) step found)

theorem full_at (n : Nat) : (T.point n).regs.Full := by
  have kept : quiet (fun instr => instr.definedS.contains execReg ||
      instr.definedS.contains (execReg + 1)) T.steps 0 n = true := by
    simp only [quiet, Nat.zero_le, decide_true, Bool.true_and, List.drop_zero, List.all_eq_true]
    intro step member
    exact List.all_eq_true.mp T.keepsExec step (List.mem_of_mem_take member)
  have := T.same_of_quiet (fun x => x.regs.pair execReg) (fun x step straight h => by
    obtain ⟨low, high⟩ := Bool.or_eq_false_iff.mp h
    simp only [Regs.pair, advance_sgpr_frame step straight (by simpa using low),
      advance_sgpr_frame step straight (by simpa using high)]) kept
  exact this.trans T.full

theorem s_frame (reg : SReg) {k n : Nat}
    (h : quiet (·.definedS.contains reg) T.steps k n = true) : T.s n reg = T.s k reg :=
  T.same_of_quiet (·.regs.sgpr reg) (fun _ step straight h =>
    advance_sgpr_frame step straight (by simpa using h)) h

theorem q_frame (low : SReg) {k n : Nat}
    (h : quiet (fun instr => instr.definedS.contains low || instr.definedS.contains (low + 1))
      T.steps k n = true) : T.q n low = T.q k low :=
  T.same_of_quiet (·.regs.pair low) (fun _ step straight h => by
    obtain ⟨low, high⟩ := Bool.or_eq_false_iff.mp h
    simp only [Regs.pair, advance_sgpr_frame step straight (by simpa using low),
      advance_sgpr_frame step straight (by simpa using high)]) h

theorem c_frame {k n : Nat} (h : quiet Instr.definesScc T.steps k n = true) : T.c n = T.c k :=
  T.same_of_quiet (·.regs.scc) (fun _ step straight h =>
    advance_scc_frame step straight h) h

theorem v_frame (reg : VReg) (lane : Fin 64) {k n : Nat}
    (h : quiet (·.definedV.contains reg) T.steps k n = true) : T.v n reg lane = T.v k reg lane :=
  congrArg (·[lane]) (T.same_of_quiet (·.regs.vgpr reg) (fun _ step straight h =>
    advance_vgpr_frame step straight (by simpa using h)) h)

def instrOf (steps : List Step) (n : Nat) : Option Instr := steps[n]?.map (·.1)

/-- Step `n` is `instr`, and `instr` passes `test`. -/
def stepIs (steps : List Step) (n : Nat) (instr : Instr) (test : Instr → Bool) : Bool :=
  match steps[n]? with
  | some step => decide (step.1 = instr) && test instr
  | none => false

theorem stepIs_sound {steps : List Step} {n : Nat} {instr : Instr} {test : Instr → Bool}
    (h : stepIs steps n instr test = true) :
    ∃ size, steps[n]? = some (instr, size) ∧ test instr = true := by
  unfold stepIs at h
  split at h
  · rename_i step found
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨step.2, by rw [found, ← h.1], h.2⟩
  · cases h

theorem s_value (reg : SReg) {n : Nat} (instr : Instr)
    (h : stepIs T.steps n instr (·.definedS.contains reg) = true) :
    T.s (n + 1) reg = instr.scalarValue (T.reads n) reg := by
  obtain ⟨size, found, writes⟩ := stepIs_sound h
  rw [s, T.point_succ found]
  exact advance_sgpr (T.full_at n) (instr, size) (by simpa using writes)

theorem q_value (low : SReg) {n : Nat} (instr : Instr)
    (h : stepIs T.steps n instr (·.definedPair == some low) = true) :
    T.q (n + 1) low = instr.pairValue (T.reads n) := by
  obtain ⟨size, found, writes⟩ := stepIs_sound h
  rw [q, T.point_succ found]
  exact advance_pair (T.full_at n) (instr, size) (by simpa using writes)

theorem c_value {n : Nat} (instr : Instr) (h : stepIs T.steps n instr (·.definesScc) = true) :
    T.c (n + 1) = instr.sccValue (T.reads n) := by
  obtain ⟨size, found, writes⟩ := stepIs_sound h
  rw [c, T.point_succ found]
  exact advance_scc (instr, size) writes

theorem v_value (reg : VReg) (lane : Fin 64) {n : Nat} (instr : Instr)
    (h : stepIs T.steps n instr (·.definedV.contains reg) = true) :
    T.v (n + 1) reg lane = instr.laneValue (T.reads n) reg lane := by
  obtain ⟨size, found, writes⟩ := stepIs_sound h
  rw [v, T.point_succ found]
  exact advance_lane (T.full_at n) (instr, size) (by simpa using writes) lane

end Trace

section Tactic

open Lean Meta Simp

/-- Evaluate a closed natural number with the kernel. -/
private def evalNat (e : Expr) : MetaM (Option Nat) := do
  match Kernel.whnf (← getEnv) (← getLCtx) (← instantiateMVars e) with
  | .ok value =>
    if let some n := value.rawNatLit? then return some n
    if value.isConstOf ``Nat.zero then return some 0
    return none
  | .error _ => return none

/-- The instruction at index `n`, as a constructor application. -/
private def instrAt (steps : Expr) (n : Nat) : MetaM (Option Expr) := do
  let whnf (e : Expr) : MetaM (Option Expr) := do
    return (Kernel.whnf (← getEnv) (← getLCtx) e).toOption
  let some entry ← whnf (mkApp2 (mkConst ``Trace.instrOf) steps (mkNatLit n)) | return none
  let_expr Option.some _ instr := entry | return none
  whnf instr

/-- Unfold `laneValue` or `scalarValue` at a known instruction. Only the written half of a pair is
kept, because evaluating the other half would follow registers the result does not use. -/
private def unfoldValue (e : Expr) : MetaM Expr := withDefault do
  let some body ← unfoldDefinition? e | return e
  let body ← whnfCore body
  let_expr ite _ condition _ yes no := body | return body
  let_expr Eq _ a b := condition | return body
  match ← evalNat a, ← evalNat b with
  | some a, some b => return if a = b then yes else no
  | _, _ => return body

/-- Move a read at point `n` to its last writer, or replace it by the written value.
`args` are the arguments of the frame and value lemmas before the indices. -/
private def resolve (trace n writes : Expr) (frame value : Name) (args : Array Expr)
    (atPoint : Expr → Expr) (allowValue : Bool) : SimpM Simp.Step := do
  let some index := (← instantiateMVars n).nat? <|> n.rawNatLit? | return .continue
  let steps := mkProj ``Trace 3 trace
  let some last ← evalNat (mkApp3 (mkConst ``lastWriter) writes steps (mkNatLit index))
    | return .continue
  let yes := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)
  if last < index then
    let k := toExpr last
    let proof := mkAppN (mkConst frame) (args ++ #[k, n, yes])
    return .visit { expr := atPoint k, proof? := proof }
  if !allowValue || last = 0 then return .continue
  let some instr ← instrAt steps (last - 1) | return .continue
  let proof := mkAppN (mkConst value) (args ++ #[toExpr (last - 1), instr, yes])
  let some (_, _, rhs) := (← inferType proof).eq? | return .continue
  return .visit { expr := ← unfoldValue rhs, proof? := proof }

private def containsS (reg : Expr) : MetaM Expr :=
  withLocalDeclD `instr (mkConst ``Instr) fun instr => do
    mkLambdaFVars #[instr] (← mkAppM ``List.contains #[mkApp (mkConst ``Instr.definedS) instr, reg])

private def containsV (reg : Expr) : MetaM Expr :=
  withLocalDeclD `instr (mkConst ``Instr) fun instr => do
    mkLambdaFVars #[instr] (← mkAppM ``List.contains #[mkApp (mkConst ``Instr.definedV) instr, reg])

private def containsPair (low : Expr) : MetaM Expr :=
  withLocalDeclD `instr (mkConst ``Instr) fun instr => do
    let defined := mkApp (mkConst ``Instr.definedS) instr
    mkLambdaFVars #[instr] (← mkAppM ``or #[← mkAppM ``List.contains #[defined, low],
      ← mkAppM ``List.contains #[defined, ← mkAppM ``HAdd.hAdd #[low, toExpr 1]]])

private def resolveRead (allowValue : Bool) (e : Expr) : SimpM Simp.Step := do
  match e.getAppFnArgs with
  | (``Trace.s, #[G, w, T, n, reg]) =>
    resolve T n (← containsS reg) ``Trace.s_frame ``Trace.s_value #[G, w, T, reg]
      (fun k => mkAppN (mkConst ``Trace.s) #[G, w, T, k, reg]) allowValue
  | (``Trace.q, #[G, w, T, n, reg]) =>
    resolve T n (← containsPair reg) ``Trace.q_frame ``Trace.q_value #[G, w, T, reg]
      (fun k => mkAppN (mkConst ``Trace.q) #[G, w, T, k, reg]) allowValue
  | (``Trace.c, #[G, w, T, n]) =>
    resolve T n (mkConst ``Instr.definesScc) ``Trace.c_frame ``Trace.c_value #[G, w, T]
      (fun k => mkAppN (mkConst ``Trace.c) #[G, w, T, k]) allowValue
  | (``Trace.v, #[G, w, T, n, reg, lane]) =>
    resolve T n (← containsV reg) ``Trace.v_frame ``Trace.v_value #[G, w, T, reg, lane]
      (fun k => mkAppN (mkConst ``Trace.v) #[G, w, T, k, reg, lane]) allowValue
  | _ => return .continue

simproc_decl frameS (Trace.s _ _ _) := resolveRead false
simproc_decl frameQ (Trace.q _ _ _) := resolveRead false
simproc_decl frameC (Trace.c _ _) := resolveRead false
simproc_decl frameV (Trace.v _ _ _ _) := resolveRead false
simproc_decl valueS (Trace.s _ _ _) := resolveRead true
simproc_decl valueQ (Trace.q _ _ _) := resolveRead true
simproc_decl valueC (Trace.c _ _) := resolveRead true
simproc_decl valueV (Trace.v _ _ _ _) := resolveRead true

/-- Evaluate register reads of a `Trace`, stopping at the given facts. -/
syntax "straight_line" (" [" Lean.Parser.Tactic.simpLemma,+ "]")? : tactic

macro_rules
  | `(tactic| straight_line) => `(tactic| straight_line [ite_true])
  | `(tactic| straight_line [$facts,*]) => `(tactic| simp only [$facts,*, valueS, valueQ, valueC,
    valueV, Instr.scalarValue, Instr.pairValue, Instr.sccValue, Instr.laneValue,
    Reads.ssrc, Reads.ssrc64, Reads.vsrc, Reads.fsrc, Reads.buffer?,
    Trace.reads_s, Trace.reads_q, Trace.reads_c, Trace.reads_v, Trace.reads_global,
    SOp2.eval, SOp2.carry, VOp1.eval, VOp2.eval, VOp3.eval, PkOp2.eval, FOp2.eval,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceMul, Nat.reduceEqDiff, Nat.reduceMod,
    Bool.false_eq_true, ite_true, ite_false, Nat.add_zero, Nat.zero_add, Nat.sub_self, Nat.mul_zero,
    BitVec.reduceToNat])

/-- Move register reads of a `Trace` to the point after their last write. -/
macro "straight_line_frame" location:(Lean.Parser.Tactic.location)? : tactic =>
  `(tactic| simp only [frameS, frameQ, frameC, frameV] $[$location]?)

end Tactic

end AMDGPU.StraightLine
