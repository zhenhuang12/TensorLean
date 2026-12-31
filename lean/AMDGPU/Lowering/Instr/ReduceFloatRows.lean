import AMDGPU.Lowering.Instr.FloatRows
import AMDGPU.Lowering.Instr.ScanRows

/-! The PTX `redux.sync` of `.f32` values. -/

namespace AMDGPU.Lowering.Rows

open F32 (decode order)

/-- The smaller or the larger position. -/
def extreme (least : Bool) (p q : WithBot (WithTop ℚ)) : WithBot (WithTop ℚ) := if least then min p q else max p q

def extremeOp (target : Target) (least : Bool) : ScanOp := .float target (if least then .min else .max)
def extremeUnit (least : Bool) : Word := if least then 0x7f800000 else 0xff800000

theorem extreme_order (target : Target) (least : Bool) (a b : Word) (p q : WithBot (WithTop ℚ)) (first : order (decode a) = some p)
    (second : order (decode b) = some q) : order (decode ((extremeOp target least).eval a b)) = some (extreme least q p) := by
  cases least
  · exact ((F32.max_expected target a b).1 p q first second).1.trans (congrArg some (max_comm p q))
  · exact (min_eval_order target a b p q first second).trans (congrArg some (min_comm p q))

theorem unit_order (least : Bool) : ∃ unit, order (decode (extremeUnit least)) = some unit ∧
    ∀ p, extreme least p unit = p ∧ extreme least unit p = p := by
  cases least
  · refine ⟨⊥, by simp [extremeUnit, F32.decode, F32.order], fun p => ?_⟩
    simp [extreme]
  · refine ⟨((⊤ : WithTop ℚ) : WithBot (WithTop ℚ)), by simp [extremeUnit, F32.decode, F32.order], fun p => ?_⟩
    have top : p ≤ ((⊤ : WithTop ℚ) : WithBot (WithTop ℚ)) := le_top
    simp only [extreme, ite_true]
    exact ⟨min_eq_left top, min_eq_right top⟩

/-- The scan keeps the position of the extreme value so far. -/
theorem scan_order (target : Target) (least : Bool) (key : Fin 64 → Nat) (active : Fin 64 → Bool) (value : Fin 64 → Word)
    (number : Nat) (values : Fin 64 → WithBot (WithTop ℚ)) (lanes : List (Fin 64))
    (numbers : ∀ lane ∈ lanes, active lane = true → key lane = number → order (decode (value lane)) = some (values lane))
    (total : Word) (p : WithBot (WithTop ℚ)) (start : order (decode total) = some p) :
    order (decode (lanes.foldl (scanValue (extremeOp target least) key
      (fun lane => if active lane then value lane else extremeUnit least) number) total)) =
      some (((lanes.filter fun lane => active lane && decide (key lane = number)).map values).foldl (extreme least) p) := by
  induction lanes generalizing total p with
  | nil => exact start
  | cons lane lanes step =>
    have later := step fun other member => numbers other (List.mem_cons_of_mem _ member)
    rw [List.foldl_cons, List.filter_cons]
    by_cases same : key lane = number
    · cases on : active lane with
      | false =>
        obtain ⟨unit, unitOrder, neutral⟩ := unit_order least
        simp only [Bool.false_and, Bool.false_eq_true, ite_false]
        refine later _ p ?_
        simp only [scanValue, same, on, ite_true, Bool.false_eq_true, ite_false]
        rw [extreme_order target least _ _ _ _ unitOrder start, (neutral p).1]
      | true =>
        simp only [same, decide_true, Bool.true_and, ite_true, List.map_cons, List.foldl_cons]
        refine later _ _ ?_
        simp only [scanValue, same, on, ite_true]
        exact extreme_order target least _ _ _ _ (numbers lane List.mem_cons_self on same) start
    · simp only [same, decide_false, Bool.and_false, Bool.false_eq_true, ite_false]
      refine later _ p ?_
      simp only [scanValue, Ne.symm same, ite_false]
      exact start

theorem extreme_list (least : Bool) (list : List (WithBot (WithTop ℚ))) (nonempty : list ≠ [])
    (unit : WithBot (WithTop ℚ)) (neutral : ∀ p, extreme least unit p = p) :
    some (list.foldl (extreme least) unit) = if least then list.min? else list.max? := by
  obtain ⟨first, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
  rw [List.foldl_cons, neutral]
  cases least
  · simp only [Bool.false_eq_true, ite_false, List.max?_cons']
    rfl
  · simp only [ite_true, List.min?_cons']
    rfl

/-- The operand or its magnitude. -/
def reduceOperand (abs : Bool) (a : Word) : Word := if abs then 0x7fffffff &&& a else a

theorem reduce_operand (abs : Bool) (temp : Nat) (a : VSrc) (r : Regs) :
    ∃ r', Run (if abs then [.vop2 .and temp (.scalar (.lit 0x7fffffff)) a] else [.vop1 .mov temp a]) r r' ∧
      Writes r r' temp (fun lane => reduceOperand abs (r.vsrc lane a)) ∧ Keeps r r' [temp] [] := by
  cases abs
  · exact vector_step fun _ => rfl
  · exact vector_step fun _ => rfl

theorem reduce_float_rows_expected : ReduceFloatRowsExpected := by
  intro target least abs t dst temp a r dstAvoids tempAvoids apart free
  have outside := dstAvoids.1 dst rfl
  have outsideTemp := tempAvoids.1 temp rfl
  obtain ⟨r₀, run₀, writes₀, keeps₀⟩ := reduce_operand abs temp a r
  obtain ⟨r₁, run₁, lanes₁, keeps₁⟩ := lane_number t r₀
  obtain ⟨r₂, run₂, writes₂, keeps₂⟩ := vector_step (r := r₁)
    (instr := .vop2 .lshrrev (t.v + 6) (.scalar (.lit 5)) (.vgpr t.v))
    (value := fun lane => VOp2.lshrrev.eval 5 (r₁.vgpr t.v)[lane]) fun _ => rfl
  have e₀ : r₀.exec = r.exec := keeps₀.sameExec (by simp)
  have e₁ : r₁.exec = r.exec := (keeps₁.sameExec (by simp)).trans e₀
  have e₂ : r₂.exec = r.exec := (keeps₂.sameExec (by simp)).trans e₁
  have source : ∀ lane : Fin 64, r.exec[lane] = true →
      r₂.vsrc lane (.vgpr temp) = reduceOperand abs (r.vsrc lane a) := by
    intro lane on
    rw [vsrc_vgpr, keeps₂.1 temp (by simp only [List.mem_singleton]; omega),
      keeps₁.1 temp (by simp only [List.mem_singleton]; omega), writes₀.active lane on]
  obtain ⟨r₃, run₃, value₃, keeps₃⟩ := scan_run (extremeOp target least) (extremeUnit least) t (·.val / 32)
    (·.val / 32) (.vgpr temp) tempAvoids free (fun lane => by omega) (fun lane => by omega) r₂ (by
      intro own active
      rw [e₂] at active
      rw [writes₂.active own (by rw [e₁]; exact active), lanes₁ own (by rw [e₀]; exact active)]
      exact warp_number own)
  obtain ⟨r₄, run₄, writes₄, keeps₄⟩ := vector_step (r := r₃) (instr := .vop1 .mov dst (.vgpr (t.v + 7)))
    (value := fun lane => (r₃.vgpr (t.v + 7))[lane]) fun _ => rfl
  have e₃ : r₃.exec = r.exec := (keeps₃.sameExec (by
    simp only [Scratch.scanSregs, List.mem_cons, List.not_mem_nil, or_false]; omega)).trans e₂
  have all := ((keeps₀.append keeps₁).append keeps₂).append keeps₃
  refine ⟨r₄, (((run₀.append run₁).append run₂).append run₃).append run₄, fun lane active values numbers => ?_,
    fun lane inactive => ?_, ?_⟩
  · rw [writes₄.active lane (by rw [e₃]; exact active), value₃ lane (by rw [e₂]; exact active)]
    obtain ⟨unit, unitOrder, neutral⟩ := unit_order least
    simp only [e₂]
    rw [scan_order target least _ (fun lane => r.exec[lane]) (fun lane => r₂.vsrc lane (.vgpr temp)) _ values _
      (fun other _ on near => by
        rw [source other on]
        exact numbers other ((mem_members r lane other).mpr ⟨on, near⟩)) _ unit unitOrder]
    refine extreme_list least ((members r lane).map values) (fun none => ?_) unit fun p => (neutral p).2
    have own := mem_lane r lane active
    rw [List.map_eq_nil_iff.mp none] at own
    cases own
  · rw [writes₄.inactive keeps₄ lane (by rw [e₃]; exact inactive), all.1 dst (by
      simp only [Scratch.scanVregs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]; omega)]
  · refine (all.append keeps₄).mono ?_ ?_
    · intro index member
      simp only [Scratch.scanVregs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at member
      simp only [List.mem_cons, mem_vregs]
      omega
    · intro index member
      simp only [Scratch.scanSregs, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, false_or] at member
      simp only [mem_sregs]
      omega

end AMDGPU.Lowering.Rows
