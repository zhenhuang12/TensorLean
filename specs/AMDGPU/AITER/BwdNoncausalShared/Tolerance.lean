import AMDGPU.AITER.BwdNoncausalShared.Placement

/-!
A launch in the domain of the tolerances is a launch of the kernel, and it gives the kernel the same bytes to read and
to write. Arguments and grid fix the sizes, so the places of the tensors do not depend on the numbers in them.
-/

noncomputable section

namespace AMDGPU.AITER.BwdNoncausalShared

open Lowering AMDGPU.AITER AMDGPU.AITER.BwdNoncausal Spec Spec.Numerics

variable {L : Dispatch} {memory : Memory}

theorem holds_whole {sizes : AttnFwd.Sizes} {state : Unit} {input : (memSpec ℝ).In sizes}
    (holds : (toleranceMemSpec ℝ).Holds ℝ L memory sizes state input) : (memSpec ℝ).Holds ℝ L memory sizes state
        input :=
  ⟨holds.1.1, holds.2⟩

/-- All sizes that a launch can have are the same. -/
theorem sizes_unique {sizes sizes' : AttnFwd.Sizes} {state state' : Unit} {input : (memSpec ℝ).In sizes}
    {input' : (memSpec ℝ).In sizes'} (first : (memSpec ℝ).Holds ℝ L memory sizes state input)
    (second : (memSpec ℝ).Holds ℝ L memory sizes' state' input') : sizes = sizes' := by
  obtain ⟨B, Hk, G, D, Lq, Lk⟩ := sizes
  obtain ⟨B', Hk', G', D', Lq', Lk'⟩ := sizes'
  obtain ⟨rfl, rfl, rfl⟩ := sizes_of first
  obtain ⟨rfl, rfl, rfl⟩ := sizes_of second
  have one := launched first
  have two := launched second
  obtain rfl : B = B' := one.gridZ.symm.trans two.gridZ
  obtain rfl : Lq = Lq' := by exact_mod_cast one.lengthQ.symm.trans two.lengthQ
  obtain rfl : Lk = Lk' := by exact_mod_cast one.lengthK.symm.trans two.lengthK
  rfl

theorem pre_whole (pre : (toleranceMemSpec ℝ).pre ℝ L memory) : (memSpec ℝ).pre ℝ L memory where
  groupSize := pre.groupSize
  legal := pre.legal
  divisible := pre.divisible
  kernarg := pre.kernarg
  holds := by
    obtain ⟨sizes, state, input, holds⟩ := pre.holds
    exact ⟨sizes, state, input, holds_whole holds⟩
  placed := by
    intro sizes state input holds layout found
    obtain ⟨sizes', state', input', holds'⟩ := pre.holds
    obtain rfl := sizes_unique (holds_whole holds') holds
    exact pre.placed sizes' state' input' holds' layout found

theorem byte_same (pre : (toleranceMemSpec ℝ).pre ℝ L memory)
    (cell : (sizes : AttnFwd.Sizes) → Layout ((memSpec ℝ).State sizes) ((memSpec ℝ).In sizes) ((memSpec ℝ).Out sizes) →
      ℤ → Width → Prop) (byte : ℕ) :
    (toleranceMemSpec ℝ).ByteOf ℝ L memory cell byte ↔ (memSpec ℝ).ByteOf ℝ L memory cell byte := by
  constructor
  · rintro ⟨sizes, state, input, layout, a, w, holds, rest⟩
    exact ⟨sizes, state, input, layout, a, w, holds_whole holds, rest⟩
  · rintro ⟨sizes, state, input, layout, a, w, holds, rest⟩
    obtain ⟨sizes', state', input', holds'⟩ := pre.holds
    obtain rfl := sizes_unique (holds_whole holds') holds
    exact ⟨sizes', state', input', layout, a, w, holds', rest⟩

theorem writable_same (pre : (toleranceMemSpec ℝ).pre ℝ L memory) (byte : ℕ) :
    (toleranceMemSpec ℝ).Writable ℝ L memory byte ↔ (memSpec ℝ).Writable ℝ L memory byte := byte_same pre _ byte

theorem readable_same (pre : (toleranceMemSpec ℝ).pre ℝ L memory) (byte : ℕ) :
    (toleranceMemSpec ℝ).Readable ℝ L memory byte ↔ (memSpec ℝ).Readable ℝ L memory byte :=
  or_congr Iff.rfl (or_congr (writable_same pre byte) (byte_same pre _ byte))

theorem access_same (pre : (toleranceMemSpec ℝ).pre ℝ L memory) :
    (toleranceMemSpec ℝ).access ℝ L memory = (memSpec ℝ).access ℝ L memory := by
  unfold MemSpec.access
  congr 1
  · exact funext fun byte => propext (readable_same pre byte)
  · exact funext fun byte => propext (writable_same pre byte)

theorem frame_same (pre : (toleranceMemSpec ℝ).pre ℝ L memory) {after : Memory}
    (frame : (memSpec ℝ).frame ℝ L memory after) :
    (toleranceMemSpec ℝ).frame ℝ L memory after :=
  fun byte outside => frame byte fun inside => outside ((writable_same pre byte).mpr inside)

end AMDGPU.AITER.BwdNoncausalShared
