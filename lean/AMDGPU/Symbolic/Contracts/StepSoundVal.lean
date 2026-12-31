import AMDGPU.Symbolic.Contracts.StepSoundValSpec
import AMDGPU.Symbolic.MetaTheory.RunSound
import AMDGPU.Symbolic.Contracts.ValueReading

namespace AMDGPU.Symbolic.Contracts

theorem step_expected : StepExpected := by
  intro Group waves P program access g i env code readbacks decisions rest p p' x events of memory h
    active ok
  have stepped := step_sound (access := access) (i := i) of memory h active ok
  exact ⟨stepped.le, stepped.next⟩

theorem run_expected : RunExpected := by
  intro Group waves P program access g i env code stops readbacks steps decisions p last x events of
    memory h active ok holds
  exact run_sound of memory steps h active ok holds

theorem code_expected : CodeExpected := Code.of_entries

theorem register_value_expected : RegisterValueExpected := by
  intro p env x h
  have vector : ∀ index id, p.regs.vgpr.get index = some id → ∀ lane : Fin 64,
      (x.regs.vgpr index)[lane] = p.regs.graph.value env id lane := by
    intro index id found lane
    have value := h.regs.vgpr index
    rw [found] at value
    exact (congrFun value.eq lane).symm
  refine ⟨vector, fun index id found lane => ?_, fun index id found lane u v reads reads' related => ?_⟩
  · have value := h.regs.sgpr index
    rw [found] at value
    exact (congrFun value.eq lane).symm
  · rw [vector index id found lane] at reads'
    have agree := bits_agree_expected 32 _ u v reads reads' related
    exact ⟨agree.1, agree.2.1⟩

end AMDGPU.Symbolic.Contracts
