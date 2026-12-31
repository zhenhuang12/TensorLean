import AMDGPU.Lowering.Contract.BindingSpec

namespace AMDGPU.Lowering.Contract

open Lean (Json)
open Spec

theorem width_expected : WidthExpected :=
  ⟨rfl, rfl, rfl, fun target => by cases target <;> exact ⟨rfl, rfl⟩, rfl, rfl, fun _ => rfl,
    fun _ _ => rfl, rfl⟩

theorem dispatch_vars_expected : DispatchVarsExpected :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem bound_names_expected : BoundNamesExpected := by
  intro name var rest
  simp [Binding.ofVars]

theorem element_vars_expected : ElementVarsExpected := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem fits_expected : FitsExpected := by
  refine ⟨fun args offset type => ?_, fun _ _ _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  unfold SrcVar.fits
  cases width : type.width? <;> simp [width]

theorem read_type_expected : ReadTypeExpected := by
  intro depth json type written
  induction written with
  | bool depth => cases depth <;> rfl
  | float depth named =>
    simp only [formatNames, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at named
    rcases named with h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := h <;>
      cases depth <;> rfl
  | int depth width signed => cases depth <;> cases width <;> rfl
  | @pointer depth json type _ read =>
    have step : readType (depth + 1) (.mkObj [("pointer", json)]) =
        (readType depth json).map .pointer := rfl
    rw [step, read]
    rfl

theorem read_var_expected : ReadVarExpected := by
  refine ⟨fun offset json type written => ?_, fun _ => rfl, fun _ _ => rfl, fun _ => rfl⟩
  have step : readVar (.mkObj [("kernarg", .num offset), ("srcType", json)]) =
      (readType 8 json).bind fun type => .ok (.kernarg offset type) := rfl
  rw [step, read_type_expected 8 json type written]
  rfl

theorem read_var_rejects : ReadVarRejects := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem captured_binding_expected : CapturedBindingExpected := by
  intro target
  cases target <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem captured_binding_rejects : CapturedBindingRejects := by
  intro target
  cases target <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tensor_map_named : TensorMapNamed := by
  intro args name map
  change Except.error (name ++ ": " ++ _) = _
  rw [String.append_assoc]
  rfl

theorem kernel_entry_expected : KernelEntryExpected := ⟨rfl, rfl, rfl, rfl⟩

theorem demangled_name_expected : DemangledNameExpected := by
  unfold DemangledNameExpected
  decide +kernel

theorem name_binding_expected : NameBindingExpected := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, rfl⟩ <;> decide +kernel

end AMDGPU.Lowering.Contract
