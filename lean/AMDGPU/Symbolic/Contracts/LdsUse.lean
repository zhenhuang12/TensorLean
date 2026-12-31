import AMDGPU.Symbolic.Contracts.LdsUseSpec
import AMDGPU.Symbolic.XorTables

namespace AMDGPU.Symbolic.Contracts

/-- The tables of `xorTables` describe the use of LDS if the kernel evaluates their check. -/
theorem LdsUseExpected.of_check {target : AMDGPU.Target} {words : List Nat} {decisions : List Bool}
    {entries : List (Option (Instr × Nat))} {places : List (Id × XorMap)} {storing : List (Nat × XorStores)} {assumed : List Nat}
    {last : SymPoint} {events : List Event} {bounds : List Nat}
    (decoded : Decode.codeInMode target Decode.Mode.standard words = .ok entries)
    (ran : run (Code.ofEntries entries) [] 60000 decisions LdsUse.start = .ok (last, events))
    (finished : last.finished = true) (wf : last.regs.graph.Wf)
    (time : timely last.regs.graph bounds events = true)
    (checked : (xorTables places storing assumed).check last.regs.graph events = true) :
    LdsUseExpected target words decisions (xorTables places storing assumed) := by
  refine ⟨entries, last, events, decoded, ran, finished, fun Group launch access g size items given => ?_⟩
  refine LdsTables.check_sound_given (atoms := fun _ => 0) wf time checked launch size (fun i => ?_) given
  exact {
    sgpr := fun _ _ found => by cases found
    item := items i
    argument := fun _ _ found => by cases found
    product := fun _ _ _ found => by cases found }

end AMDGPU.Symbolic.Contracts
