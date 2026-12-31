import AMDGPU.Symbolic.Contracts.LdsUseSpec
import AMDGPU.Symbolic.XorTables

namespace AMDGPU.Symbolic.Contracts

/-- The tables of `xorTables` describe the use of LDS if the kernel evaluates their check. -/
theorem LdsUseExpected.of_check {target : AMDGPU.Target} {words : List Nat} {decisions : List Bool}
    {entries : List (Option (Instr × Nat))} {places : List (Id × XorMap)} {storing : List (Nat × XorStores)} {swapped : List Nat}
    {numbers : List Id}
    {last : SymPoint} {events : List Event} {bounds : List Nat}
    (decoded : Decode.codeInMode target Decode.Mode.standard words = .ok entries)
    (ran : run (Code.ofEntries entries) [] 60000 decisions LdsUse.start = .ok (last, events))
    (finished : last.finished = true) (wf : last.regs.graph.Wf)
    (time : timely last.regs.graph bounds events = true)
    (checked : (xorTables places storing swapped numbers).check last.regs.graph events = true) :
    LdsUseExpected target words decisions (xorTables places storing swapped numbers) := by
  refine ⟨entries, last, events, decoded, ran, finished, fun Group launch access g size items => ?_⟩
  have known (i : Fin 4) : (Known.items i).Holds (fun _ => 0) (storedEnv launch last.regs.graph events g i) := {
    sgpr := fun _ _ found => by cases found
    item := items i
    argument := fun _ _ found => by cases found
    product := fun _ _ _ found => by cases found }
  exact ⟨LdsTables.check_sound_before wf time checked launch size known,
    LdsTables.check_sound_given wf time checked launch size known⟩

end AMDGPU.Symbolic.Contracts
