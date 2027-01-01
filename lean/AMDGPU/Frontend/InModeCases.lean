import AMDGPU.Frontend.ModeSpec

/-! The rules of the decoder for each mode are those of the tables in `ModeSpec`. -/

namespace AMDGPU.Frontend

open Decode (Mode)

set_option maxHeartbeats 4000000 in
theorem flushed_rule (instr : Instr) : (Decode.flushed instr).toOption = (flushRule instr).meaning instr := by
  cases instr
  case fop1 target op dst a => cases op <;> rfl
  case vop2 op dst a b => cases op <;> rfl
  case sdwa op dst a b place => cases op <;> rfl
  case cvtSdwa target op dst a => cases op <;> rfl
  case vcmp op dst a b => cases op <;> rfl
  case vcmpSdwa op dst a b => cases op <;> rfl
  case atomic op result address data compare => cases op <;> rfl
  case matrix target form dst a b c => obtain ⟨format, large, deep, clamp⟩ := form; cases format <;> rfl
  all_goals rfl

theorem ieee_rule (instr : Instr) : Decode.needsIeee instr = dependsOnIeee instr := by
  cases instr
  case fop2 target op dst a b => cases op <;> rfl
  case fop2Dpp target flush keep op dst a b select => cases op <;> rfl
  case fop3 target op dst a b c => cases op <;> rfl
  case f64 target op dst a b c => cases op <;> rfl
  case f16 target op upper dst a b c => cases op <;> rfl
  case pkF16 target op dst a b c => cases op <;> rfl
  all_goals rfl

theorem overflow_rule (instr : Instr) : (Decode.clamped instr).toOption = (overflowRule instr).meaning instr := by
  cases instr
  case fop1 target op dst a => cases op <;> rfl
  case vop2 op dst a b => cases op <;> rfl
  case cvtSdwa target op dst a => cases op <;> rfl
  case matrix target form dst a b c => obtain ⟨format, large, deep, clamp⟩ := form; cases format <;> rfl
  all_goals rfl

theorem index_rule (vgprs : Nat) (instr : Instr) :
    (Decode.indexed vgprs instr).toOption = (resolvedMode instr <|> (indexRule vgprs instr).meaning instr) := by
  cases instr
  case vop1 op dst a =>
    cases op <;> cases a <;> try rfl
    rename_i src
    by_cases low : dst < accReg ∧ src < accReg
    · simp [Decode.indexed, resolvedMode, indexRule, low, ModeRule.meaning, Decode.require, Except.toOption, bind, Except.bind,
        pure, Except.pure]
    · have : (decide (dst < accReg) && decide (src < accReg)) = false := by simpa using low
      simp [Decode.indexed, resolvedMode, indexRule, low, this, ModeRule.meaning, Decode.require, Except.toOption, bind,
        Except.bind]
  all_goals rfl

theorem toOption_bind {α β : Type} (first : Except String α) (next : α → Except String β) :
    (first >>= next).toOption = first.toOption.bind fun value => (next value).toOption := by
  cases first <;> rfl

theorem toOption_require (condition : Bool) (message : String) :
    (Decode.require condition message).toOption = if condition then some () else none := by
  cases condition <;> rfl

theorem setMode_overflow (offset width value : Nat) (resolved : Bool) :
    Decode.clamped (.setMode offset width value resolved) = .ok (.setMode offset width value resolved) := rfl

theorem clamped_resolved {instr own : Instr} (made : Decode.clamped instr = .ok own) :
    resolvedMode own = resolvedMode instr := by
  unfold Decode.clamped at made
  split at made
  all_goals first
    | (cases made; done)
    | (cases made; rfl)
    | (obtain ⟨_, _, made⟩ := Result.bind_ok made; cases made; rfl)

/-- The last step of `Decode.inMode`. -/
def finalStep (mode : Mode) (own : Instr) : Result Instr :=
  match own, Decode.field mode 4 2 with
  | .setMode offset width value _, _ => return .setMode offset width value true
  | _, 3 => return own
  | _, 0 => Decode.flushed own
  | _, _ => .error "denormal mode of binary32"

theorem final_step (mode : Mode) (own : Instr) : (finalStep mode own).toOption =
    (resolvedMode own <|> if Decode.field mode 4 2 = 3 then some own
      else if Decode.field mode 4 2 = 0 then (flushRule own).meaning own else none) := by
  cases set_ : resolvedMode own with
  | some result =>
    cases own <;> first | (cases set_; done) | (cases set_; rfl)
  | none =>
    unfold finalStep
    split
    · cases set_
    · next kept => simp only [kept, ite_true]; rfl
    · next flush =>
      rw [flushed_rule, flush]; rfl
    · next three zero => rw [ite_eq_right three, ite_eq_right zero]; rfl

theorem in_mode_expected : InModeExpected := by
  intro vgprs mode instr
  have bits : ∀ low count, mode / 2 ^ low % 2 ^ count = Decode.field mode low count := fun low count => by
    rw [Decode.field, Nat.shiftRight_eq_div_pow]
  unfold meaningIn
  simp only [bits]
  change (Decode.inMode vgprs mode instr).toOption = _
  have unfolded : Decode.inMode vgprs mode instr =
      if Decode.field mode 27 1 = 1 then Decode.indexed vgprs instr >>= pure
      else Decode.require (Decode.field mode 0 4 == 0) "rounding mode" >>= fun _ =>
        Decode.require (Decode.field mode 6 2 == 3) "denormal mode of binary16 and binary64" >>= fun _ =>
        Decode.require (Decode.field mode 8 2 == 3 || !Decode.needsIeee instr)
          "minimum, maximum or clamp without IEEE and DX10_CLAMP" >>= fun _ =>
        (if Decode.field mode 23 1 = 1 then Decode.clamped instr else pure instr) >>= finalStep mode := by
    unfold Decode.inMode
    by_cases index : Decode.field mode 27 1 = 1
    · simp only [Decode.indexBit, index, ite_true]
      cases Decode.indexed vgprs instr <;> rfl
    · simp only [Decode.indexBit, index, ite_false]
      by_cases overflow : Decode.field mode 23 1 = 1
      · simp only [overflow, ite_true]; rfl
      · simp only [overflow, ite_false]; rfl
  rw [unfolded]
  by_cases index : Decode.field mode 27 1 = 1
  · rw [ite_eq_left index, ite_eq_left index, ← index_rule]
    cases Decode.indexed vgprs instr <;> rfl
  rw [ite_eq_right index, ite_eq_right index]
  simp only [toOption_bind, toOption_require, ieee_rule]
  by_cases round : Decode.field mode 0 4 = 0
  case neg => simp [round]
  by_cases wide : Decode.field mode 6 2 = 3
  case neg => simp [round, wide]
  by_cases ieee : Decode.field mode 8 2 = 3 ∨ dependsOnIeee instr = false
  case neg =>
    have bad : (Decode.field mode 8 2 == 3 || !dependsOnIeee instr) = false := by
      simp only [not_or] at ieee
      simp [ieee.1, ieee.2]
    simp [round, wide, ieee, bad]
  have good : (Decode.field mode 8 2 == 3 || !dependsOnIeee instr) = true := by
    rcases ieee with h | h <;> simp [h]
  have allowed : Decode.field mode 0 4 = 0 ∧ Decode.field mode 6 2 = 3 ∧
      (Decode.field mode 8 2 = 3 ∨ dependsOnIeee instr = false) := ⟨round, wide, ieee⟩
  rw [ite_eq_left allowed, ite_eq_left (by simp [round]), ite_eq_left (by simp [wide]), ite_eq_left good]
  simp only [Option.bind_some, ← toOption_bind]
  by_cases overflow : Decode.field mode 23 1 = 1
  · rw [ite_eq_left overflow, ite_eq_left overflow, ← overflow_rule]
    cases made : Decode.clamped instr with
    | error =>
      have none_ : resolvedMode instr = none := by
        cases instr <;> first | rfl | (rw [setMode_overflow] at made; cases made)
      rw [none_]; rfl
    | ok own =>
      change (finalStep mode own).toOption = (_ <|> (some own).bind _)
      rw [final_step, clamped_resolved made]; rfl
  · rw [ite_eq_right overflow, ite_eq_right overflow]
    exact final_step mode instr

end AMDGPU.Frontend
