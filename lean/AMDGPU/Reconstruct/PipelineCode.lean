import AMDGPU.Reconstruct.PipelineWork
import AMDGPU.Reconstruct.Streams

/-! Proofs of the statements in `PipelineCodeSpec`. They are `PipelineWorkSpec` for waves that only synchronize. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem code_expected : CodeExpected := by
  intro Group _ waves ι program start C site prog fits apart single ready quiet
  have none (i : ι) := no_work_expected Group waves C (site i).1 (prog i)
  obtain ⟨S, counters, sites, progs, obeys, -⟩ := work_expected Group waves ι program start C site prog (fun _ _ => []) _ _ fits apart single
    (fun i _ _ => (none i).2)
    ⟨fun i => by rw [(none i).1]; exact ready.laid i, fun i => ⟨ready.running i, ready.idle i, ready.one i, ready.ticket i⟩, ready.zero, ready.clean⟩ quiet
  exact ⟨S, counters, sites, progs, obeys⟩

theorem ready_expected : ReadyExpected := by
  intro Group _ _ waves C prog
  obtain ⟨program, start, ready, quiet, -⟩ := work_ready_expected Group waves C (fun _ _ => []) prog fun _ _ _ member => nomatch member
  refine ⟨program, start, ⟨fun i => ?_, fun i => (ready.between i).running, fun i => (ready.between i).idle, fun i => (ready.between i).one,
    fun i => (ready.between i).ticket, ready.zero, ready.clean⟩, quiet⟩
  rw [← (no_work_expected Group waves C i.1 (prog i)).1]
  exact ready.laid i

theorem streams_end_expected : StreamsEndExpected := by
  intro ι _ _ S Group _ waves site C valid fits apart known sizes program start ready quiet
  obtain ⟨rank, ordered⟩ := streams_expected _ S valid
  have single : ∀ i, ∀ a ∈ S.program.model.prog i, a.Single C (site i).1 := fun i a mem => by
    refine ⟨(known _ a mem).1, (known _ a mem).2, fun o amount same => ?_⟩
    obtain ⟨job, -, act⟩ := List.mem_map.mp mem
    cases job <;> cases act.trans same <;> rfl
  obtain ⟨stages, counters, sites, prog, obeys⟩ := code_expected Group waves ι program start C site _ fits apart single ready quiet
  have same : stages.model = S.program.model := by
    unfold Stages.model
    rw [counters, prog]
    have need : (fun o (_ : Nat) => C.expected o) = S.program.model.need := by
      funext o phase; exact sizes o phase
    rw [need]
  have ends := ends_expected Group waves ι program start stages S.program.plan obeys (same ▸ rings_expected _ _ rank ordered)
  unfold Stages.wave at ends
  rw [sites] at ends
  exact ends

theorem counters_expected : CountersExpected := by
  intro ι _ S Group home few
  let acts := Finset.univ.biUnion fun i => (S.program.model.prog i).toFinset.image Act.counter
  let C : Counters Group := ⟨acts.sup id + 1, fun _ => home, fun o => 4 * o, fun o => S.program.model.need o 0⟩
  refine ⟨C, fun _ => rfl, fun i a mem => ?_, fun _ _ => rfl, fun _ => rfl, fun room => ⟨fun o less => ⟨?_, ?_, ?_⟩, fun o _ o' _ other _ => ?_⟩⟩
  · refine Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩))
    exact List.mem_toFinset.mpr mem
  · exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  · exact max_lt (by decide) (lt_of_le_of_lt (Finset.card_le_univ _) few)
  · refine lt_of_lt_of_le (show 4 * o < 4 * C.number by omega) room
  · show 4 * o + 4 ≤ 4 * o' ∨ 4 * o' + 4 ≤ 4 * o; omega

end AMDGPU.Pipeline
