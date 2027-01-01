import AMDGPU.Lowering.Instr.DivideFloat
import AMDGPU.Lowering.Instr.LaneSteps
import AMDGPU.Lowering.Instr.MathRowsSpec
import AMDGPU.Lowering.Instr.ConvertOnce

/-! Proofs that the sequences of `MathRowsSpec` compute `MathRow.eval` in every type. The errors are in `MathNear`. -/

namespace AMDGPU.Lowering.Rows

open F32 (decode)
open Symbolic (log2eCode ln2Code)

/-- The sequences as steps of one lane. -/
def MathRow.steps (op : MathRow) (target : Target) (x p : Nat) : List LaneStep :=
  let read (register : Nat) : FSrc := ⟨.vgpr register, false⟩
  let lit (word : Word) : VSrc := .scalar (.lit word)
  let float (word : Word) : FSrc := ⟨lit word, false⟩
  let pick (no yes : Word) : LaneStep :=
    .one (.vcndmask (x + 1) (lit no) (lit yes) p) (x + 1) fun view => if view.bit p then yes else no
  let ldexp : LaneStep :=
    .one (.fop2 target .ldexp x (read x) (read (x + 1))) x fun view => F32.ldexp target (view.word x) (view.word (x + 1))
  let scaled (op : ApproxOp) : List LaneStep :=
    [.flag (.vcmp .gtF32 p (lit 0x00800000) (.vgpr x)) p fun view => F32.less (view.word x) 0x00800000, pick 0 32, ldexp,
      .one (.approx target op x (.vgpr x)) x fun view => op.eval target (view.word x)]
  let log2 := scaled .log ++ [pick 0 0x42000000,
    .one (.fop2 target .add x (read x) ⟨.vgpr (x + 1), true⟩) x
      fun view => F32.add target (view.word x) (F32.negate target (view.word (x + 1)))]
  let root (op : ApproxOp) (back : Word) := scaled op ++ [pick 0 back, ldexp]
  match op with
  | .exp => [.one (.fop2 target .mul x (float log2eCode) (read x)) x fun view => F32.mul target log2eCode (view.word x),
      .one (.approx target .exp x (.vgpr x)) x fun view => ApproxOp.exp.eval target (view.word x)]
  | .log2 => log2
  | .log => log2 ++ [.one (.fop2 target .mul x (float ln2Code) (read x)) x fun view => F32.mul target ln2Code (view.word x)]
  | .sqrt => root .sqrt (-16)
  | .rsqrt => root .rsq 16
  | .tanh =>
    [.one (.vop2 .and (x + 1) (lit 0x7fffffff) (.vgpr x)) (x + 1) fun view => 0x7fffffff &&& view.word x,
      .flag (.vcmp .gtF32 p (lit tenCode) (.vgpr (x + 1))) p fun view => F32.less (view.word (x + 1)) tenCode,
      .one (.vcndmask (x + 2) (lit tenCode) (.vgpr (x + 1)) p) (x + 2)
        fun view => if view.bit p then view.word (x + 1) else tenCode,
      .one (.fop2 target .add (x + 2) (read (x + 2)) (read (x + 2))) (x + 2)
        fun view => F32.add target (view.word (x + 2)) (view.word (x + 2)),
      .one (.fop2 target .mul (x + 2) (float log2eCode) (read (x + 2))) (x + 2)
        fun view => F32.mul target log2eCode (view.word (x + 2)),
      .one (.approx target .exp (x + 2) (.vgpr (x + 2))) (x + 2) fun view => ApproxOp.exp.eval target (view.word (x + 2)),
      .one (.fop2 target .add (x + 2) (read (x + 2)) (float 0x3f800000)) (x + 2)
        fun view => F32.add target (view.word (x + 2)) 0x3f800000,
      .one (.approx target .rcp (x + 2) (.vgpr (x + 2))) (x + 2) fun view => ApproxOp.rcp.eval target (view.word (x + 2)),
      .one (.fop3 target .fma (x + 2) (float minusTwoCode) (read (x + 2)) (float 0x3f800000)) (x + 2)
        fun view => F32.fma target minusTwoCode (view.word (x + 2)) 0x3f800000,
      .one (.fop2 target .mul (x + 3) (read (x + 1)) (read (x + 1))) (x + 3)
        fun view => F32.mul target (view.word (x + 1)) (view.word (x + 1)),
      .one (.fop3 target .fma (x + 3) (float minusThirdCode) (read (x + 3)) (float 0x3f800000)) (x + 3)
        fun view => F32.fma target minusThirdCode (view.word (x + 3)) 0x3f800000,
      .one (.fop2 target .mul (x + 3) (read (x + 1)) (read (x + 3))) (x + 3)
        fun view => F32.mul target (view.word (x + 1)) (view.word (x + 3)),
      .flag (.vcmp .gtF32 p (.vgpr (x + 1)) (lit fifthCode)) p fun view => F32.less fifthCode (view.word (x + 1)),
      .one (.vcndmask (x + 2) (.vgpr (x + 3)) (.vgpr (x + 2)) p) (x + 2)
        fun view => if view.bit p then view.word (x + 2) else view.word (x + 3),
      .one (.vop3 .bfi x (lit 0x7fffffff) (.vgpr (x + 2)) (.vgpr x)) x
        fun view => VOp3.bfi.eval 0x7fffffff (view.word (x + 2)) (view.word x)]

theorem math_words (target : Target) (op : MathRow) (x p : Nat) (r : Regs) (free : p + 4 ≤ execReg) :
    ∃ r', Run (op.code target x p) r r' ∧
      (∀ lane : Fin 64, r.exec[lane] = true → (r'.vgpr x)[lane] = op.eval target (r.vgpr x)[lane]) ∧
      Keeps r r' [x, x + 1, x + 2, x + 3] [p, p + 1] := by
  have bit (r : Regs) (lane : Fin 64) : (viewOf r [p] lane).bit p = r.mask p lane := by simp [viewOf]
  have valid : ∀ step ∈ op.steps target x p, step.Valid [p] := by
    cases op <;>
      simp only [MathRow.steps, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, false_imp_iff,
        implies_true, and_true]
    all_goals (repeat' refine And.intro ?_ ?_)
    all_goals first
      | (intro r next
         simp only [bit]
         rfl)
      | exact fun _ _ => rfl
  have pairs : ∀ step ∈ op.steps target x p, ∀ low ∈ step.pairs, low ∈ [p] := by
    cases op <;> simp [MathRow.steps, LaneStep.pairs]
  have same : (op.steps target x p).map LaneStep.instr = op.code target x p := by cases op <;> rfl
  obtain ⟨r', run, active, -, keeps⟩ := lanes_run [p] ⟨by simp; omega, by simp⟩ (op.steps target x p)
    (fun step member => ⟨valid step member, pairs step member⟩) r
  refine ⟨r', same ▸ run, fun lane on => (congrArg (fun view => view.word x) (active lane on)).trans ?_,
    keeps.mono ?_ fun index member => ?_⟩
  · change _ = op.eval target ((viewOf r [p] lane).word x)
    generalize viewOf r [p] lane = view
    cases op <;>
      simp [MathRow.steps, runLanes, LaneStep.apply, MathRow.eval, scaledRoot, Symbolic.MathOp.eval, Symbolic.log2Sequence, tanhMagnitude]
  · cases op <;> simp [MathRow.steps, LaneStep.words]
  · simp only [List.mem_flatMap] at member
    obtain ⟨low, ⟨step, inside, here⟩, index_⟩ := member
    have := pairs step inside low here
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this index_ ⊢
    omega

theorem math_element_expected : MathElementExpected := by
  intro target op element high dst a temp p r wide single free apart
  obtain ⟨r₁, run₁, value₁, k₁⟩ := load_element target element wide temp a high single r
  obtain ⟨r₂, run₂, value₂, k₂⟩ := math_words target op temp p r₁ free
  obtain ⟨r₃, value, run₃, w₃, value₃, k₃⟩ := store_element target element wide dst temp (temp + 1) p r₂ free (by omega) (by omega)
  have exec : @Eq ℕ execReg 126 := rfl
  have e₁ : r₁.exec = r.exec := k₁.sameExec (by simp)
  have e₂ : r₂.exec = r.exec := (k₂.sameExec (by simp; omega)).trans e₁
  have before := k₁.append k₂
  refine ⟨r₃, value, run₁.append (run₂.append run₃), fun lane => ?_, fun lane on => ?_, (before.append k₃).mono ?_ ?_⟩
  · rw [w₃ lane, e₂, before.1 dst (by simp; omega)]
  · exact ⟨_, value₁ lane on, by rw [← value₂ lane (by rw [e₁]; exact on)]; exact value₃ lane⟩
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [List.mem_cons, mem_block]
    rcases member with (h | h) | h | h
    · omega
    · omega
    · exact .inl h
    · rw [mem_block] at h
      omega
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at member
    rw [mem_block] at member ⊢
    omega

theorem packed_math_expected : PackedMathExpected := by
  intro target op element dst a temp p r short free apart vector scalar
  have wide : element ≠ .f64 := by rcases short with rfl | rfl <;> nofun
  have single : element ≠ .f32 := by rcases short with rfl | rfl <;> nofun
  have exec : @Eq ℕ execReg 126 := rfl
  obtain ⟨r₁, low, run₁, writes₁, value₁, keeps₁⟩ := math_element_expected target op element false (temp + 6) a temp p r
    wide (fun _ => rfl) free (by omega)
  obtain ⟨r₂, high, run₂, writes₂, value₂, keeps₂⟩ := math_element_expected target op element true (temp + 7) a temp p r₁
    wide (fun h => absurd h single) free (by omega)
  obtain ⟨r₃, run₃, writes₃, keeps₃⟩ := vector_step (r := r₂)
    (instr := .vop2 .and (temp + 6) (.scalar (.lit 0xffff)) (.vgpr (temp + 6)))
    (value := fun lane => VOp2.and.eval 0xffff (r₂.vgpr (temp + 6))[lane]) fun _ => rfl
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃)
    (instr := .vop3 .lshlOr dst (.vgpr (temp + 7)) (.scalar (.lit 16)) (.vgpr (temp + 6)))
    (value := fun lane => VOp3.lshlOr.eval (r₃.vgpr (temp + 7))[lane] 16 (r₃.vgpr (temp + 6))[lane]) fun _ => rfl
  have e₁ : r₁.exec = r.exec := keeps₁.sameExec (away_exec free)
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (away_exec free)).trans e₁
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by simp)).trans e₂
  have operand (lane : Fin 64) : r₁.vsrc lane a = r.vsrc lane a :=
    keeps₁.sameSource a
      (fun index same member => by
        have := vector index same
        rw [List.mem_cons, mem_block] at member
        omega)
      (fun index same member => by
        have := scalar index same
        rw [mem_block] at member
        omega) lane
  have before := (keeps₁.append keeps₂).append keeps₃
  have joined : ∀ lane : Fin 64, r.exec[lane] = true →
      (r₄.vgpr dst)[lane] = VOp3.lshlOr.eval (high lane) 16 (VOp2.and.eval 0xffff (low lane)) := fun lane on => by
    rw [writes₄.active lane (by rw [e₃]; exact on), keeps₃.1 (temp + 7) (by simp), writes₂.active lane (by rw [e₁]; exact on),
      writes₃.active lane (by rw [e₂]; exact on), keeps₂.1 (temp + 6) (by rw [List.mem_cons, mem_block]; omega),
      writes₁.active lane on]
  refine ⟨r₄, fun lane => (r₄.vgpr dst)[lane], run₁.append (run₂.append (run₃.append run₄)), fun lane => ?_, fun lane on upper => ?_,
    (before.append keeps₄).mono ?_ ?_⟩
  · cases on : r.exec[lane] with
    | true => rfl
    | false =>
      have := writes₄ lane
      rw [e₃, on, before.1 dst fun member => by
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
        rw [mem_block] at member
        omega] at this
      exact this
  · obtain ⟨joinedLow, joinedHigh⟩ := joined_halves (low lane) (high lane)
    simp only [joined lane on]
    cases upper with
    | false =>
      obtain ⟨x, first, second⟩ := value₁ lane on
      exact ⟨x, first, rounds_half short joinedLow second⟩
    | true =>
      obtain ⟨x, first, second⟩ := value₂ lane (by rw [e₁]; exact on)
      rw [operand] at first
      exact ⟨x, first, rounds_half short joinedHigh second⟩
  · intro index member
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
    rw [mem_block] at member
    rw [List.mem_cons, mem_block]
    omega
  · intro index member
    simp only [List.mem_append, List.not_mem_nil, or_false] at member ⊢
    tauto

end AMDGPU.Lowering.Rows
