import AMDGPU.Frontend.Launch

open AMDGPU AMDGPU.Launch

/- Check the conclusion of check_sound without using the checker's
Accepts, Fits, Before, machine or Target.lanes definitions. -/
def ExpectedLaunch (t : Target) (d : Descriptor) : Prop :=
  d.flags % 256 = (match t with | .gfx950 => 0x4f | .gfx942 => 0x4c) ∧
  d.wave = 64 ∧ d.address % 64 = 0 ∧
  (d.address : Int) + d.entryOffset = d.entryPC ∧ d.entryPC % 256 = 0 ∧
  0 < d.codeBytes ∧ d.codeBytes % 4 = 0 ∧
  (∀ a ∈ d.args, 0 ≤ a.offset ∧ 0 < a.size ∧ a.offset + a.size ≤ d.kernargBytes) ∧
  d.args.Pairwise (fun a b => a.offset + a.size ≤ b.offset)
