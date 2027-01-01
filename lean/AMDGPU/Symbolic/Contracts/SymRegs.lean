import AMDGPU.Symbolic.Contracts.SymRegsSpec
import AMDGPU.Symbolic.MetaTheory.RunSound

namespace AMDGPU.Symbolic.Contracts

theorem launch_expected : LaunchExpected := fun _ known holds => launch_describes known holds

theorem register_reads_expected : RegisterReadsExpected := by
  intro env r S h
  refine ⟨fun index => ?_, fun index => ?_, ?_⟩
  · have read := readS_runs (env := env) (r := r) (G := S.graph) index S h (.refl _)
    exact ⟨read.describes, read.post⟩
  · have read := readV_runs (env := env) (r := r) (G := S.graph) index S h (.refl _)
    exact ⟨read.describes, read.post⟩
  · have read := readScc_runs (env := env) (r := r) (G := S.graph) S h (.refl _)
    exact ⟨read.describes, read.post⟩

theorem register_writes_expected : RegisterWritesExpected :=
  fun _ _ _ _ _ h writes => (applyAll_sound h writes).1

theorem register_values_expected : RegisterValuesExpected := fun _ _ _ h => h.eq_values

/-- A computation of an effect that is only `unsupported` if `P` holds. -/
def OnlyIf (P : Prop) (m : SymM SymEffect) : Prop := ∀ S, (m S).2 = .unsupported → P

namespace OnlyIf

variable {P : Prop}

theorem pure {value : SymEffect} (h : value ≠ .unsupported) : OnlyIf P (Pure.pure value) :=
  fun _ same => absurd same h

theorem rejected (h : P) : OnlyIf P (Pure.pure .unsupported) := fun _ _ => h

theorem bind {α : Type} {m : SymM α} {next : α → SymM SymEffect} (h : ∀ value, OnlyIf P (next value)) :
    OnlyIf P (m >>= next) := fun S => h (m S).2 (m S).1

theorem located {address : AMDGPU.Address} {next : Option Place → SymM SymEffect}
    (unplaced : Unplaced address → P) (h : ∀ place, OnlyIf P (next (some place))) :
    OnlyIf P (locate address >>= next) := by
  intro S same
  change (next (locate address S).2 (locate address S).1).2 = _ at same
  cases found : (locate address S).2 with
  | none =>
    refine unplaced ?_
    cases address with
    | flat | bufferBase | bufferIndex => trivial
    | _ => cases found
  | some place => rw [found] at same; exact h place _ same

end OnlyIf

/-- Take a computation apart until it returns an effect. -/
macro "effects" : tactic => `(tactic| repeat first
  | with_reducible refine OnlyIf.located id fun _ => ?_
  | with_reducible refine OnlyIf.bind fun _ => ?_
  | exact OnlyIf.pure (by simp)
  | split)

theorem instructions_expected : InstructionsExpected := by
  intro instr next S
  revert S
  change OnlyIf (Rejected instr) (effect instr next)
  cases instr with
  | trap | saveexec | cacheControl
  | cvtSdwa | vcmpSdwa | cndmaskSign | movDppKeep | fop2Dpp | fmaMix | indexOn
  | movIndexed | sloadOffset | dsPermute
  | cndmaskSdwa | vcmp64 | vcmpSign | madConst | f64 | f64Scale | f64Fmas
  | cvtF32F64 | cvtF64F32 | vcmpLtF64 | ldsLoad | matrixScaled | unpackFp8
  | wideAtomic | f64Ldexp | cvtIntF64 | cvtF64Int | vcmpF64 | f16 | pkF16 | packBf8 =>
    exact OnlyIf.rejected trivial
  | lshlAdd64 dst value shift addend =>
    dsimp only [effect]
    refine OnlyIf.bind fun _ => OnlyIf.bind fun _ => OnlyIf.bind fun _ => ?_
    split
    · rename_i large; exact OnlyIf.rejected large
    · effects
  | setMode offset width value resolved =>
    cases resolved
    · exact OnlyIf.rejected rfl
    · exact OnlyIf.pure (by simp)
  | permlane32Swap a b | permlane16Swap a b | flushCompare op dst a b =>
    dsimp only [effect]
    split
    · rename_i same; exact OnlyIf.rejected same
    · effects
  | atomic op result address data sc =>
    dsimp only [effect]
    refine OnlyIf.bind fun _ => ?_
    cases result with
    | some => exact OnlyIf.bind fun _ => OnlyIf.rejected (.inl (by simp))
    | none =>
      cases kind : op.rmw? with
      | none => exact OnlyIf.bind fun _ => OnlyIf.rejected (.inr (.inl kind))
      | some pair =>
        refine OnlyIf.located (fun unplaced => .inr (.inr unplaced)) fun _ => ?_
        effects
  | _ => dsimp only [effect]; effects

end AMDGPU.Symbolic.Contracts
