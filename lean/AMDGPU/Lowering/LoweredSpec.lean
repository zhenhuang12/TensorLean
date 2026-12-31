import AMDGPU.Lowering.Lower
import Spec.SpecDefinition

/-!
A kernel specification lowered onto an AMDGPU launch, as `{pre} kernel {post}` for each state and
input. A specification without a layout describes no launch: its precondition is false.
-/

namespace AMDGPU.Lowering

open Spec

variable {In Out State : Type}

/-- Memory at launch holds the state and inputs, which meet `Pre`. -/
def LaunchHolds (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] (spec : KernelSpec In Out State)
    (binding : Binding) (L : Dispatch) (state : State) (input : In) (memory : Memory) : Prop :=
  match spec.Layout with
  | some layout =>
    spec.Pre state input ∧ lower (𝕜 := 𝕜) binding L layout.inputs (state, input) memory
  | none => False

/-- Memory at exit holds `f_machine state input` and `f_math state input`, to each output's
tolerance. Workspace cells hold no value of the specification. -/
def ExitHolds (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] {μ : Type} [MemRead μ 𝕜]
    (spec : KernelSpec In Out State) (binding : Binding) (L : Dispatch) (state : State)
    (input : In) (memory : μ) : Prop :=
  match spec.Layout with
  | some layout =>
    lower (𝕜 := 𝕜) binding L (layout.outputs.filter (!·.workspace))
      ⟨state, input, spec.f_machine state input, spec.f_math state input⟩ memory
  | none => False

/-- Memory at exit is right for every state and input that memory at launch holds. -/
def Computes (𝕜 : Type) [Field 𝕜] [LinearOrder 𝕜] {μ : Type} [MemRead μ 𝕜]
    (spec : KernelSpec In Out State) (binding : Binding) (L : Dispatch) (before : Memory)
    (after : μ) : Prop :=
  ∀ state input, LaunchHolds 𝕜 spec binding L state input before →
    ExitHolds 𝕜 spec binding L state input after

end AMDGPU.Lowering
