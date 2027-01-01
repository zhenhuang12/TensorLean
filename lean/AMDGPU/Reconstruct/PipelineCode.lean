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
  obtain ⟨program, start, ready, quiet, -, -⟩ := work_ready_expected Group waves C (fun _ _ => []) prog (fun _ => 0) (fun _ _ _ member => nomatch member) fun _ _ _ => by
    rw [read_bytes _ _ 0 fun k _ => by interval_cases k <;> rfl]; rfl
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
  intro ι _ S Group home small
  let acts := Finset.univ.biUnion fun i => (S.program.model.prog i).toFinset.image Act.counter
  let C : Counters Group := ⟨acts.sup id + 1, fun _ => home, fun o => 4 * o, fun o => S.program.model.need o 0⟩
  refine ⟨C, fun _ => rfl, fun i a mem => ?_, fun _ _ => rfl, fun _ => rfl, fun room => ⟨fun o less => ⟨?_, ?_, ?_⟩, fun o _ o' _ other _ => ?_⟩, fun K valid few => ?_⟩
  · refine Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_image.mpr ⟨a, ?_, rfl⟩⟩))
    exact List.mem_toFinset.mpr mem
  · exact Nat.lt_of_lt_of_le Nat.one_pos (Nat.le_max_left _ _)
  · exact max_lt (by decide) (lt_of_le_of_lt (Finset.card_le_univ _) small)
  · refine lt_of_lt_of_le (show 4 * o < 4 * C.number by omega) room
  · show 4 * o + 4 ≤ 4 * o' ∨ 4 * o' + 4 ≤ 4 * o; omega
  · refine Nat.succ_le_succ (Finset.sup_le fun o member => ?_)
    obtain ⟨i, -, member⟩ := Finset.mem_biUnion.mp member
    obtain ⟨a, listed, rfl⟩ := Finset.mem_image.mp member
    have listed : a ∈ (S.program.jobs i).map S.program.act := List.mem_toFinset.mp listed
    obtain ⟨job, done, rfl⟩ := List.mem_map.mp listed
    have ring {r n : Nat} (inside : n < S.program.items r) : 3 * Nat.pair r (n % S.program.slots r) + 1 ≤ 3 * max S.rings K ^ 2 := by
      obtain ⟨known, -⟩ := S.items_iff.mp inside
      have slot : n % S.program.slots r < K := (Nat.mod_lt n (valid.slots r)).trans_le (few r known)
      have := Nat.pair_lt_max_add_one_sq r (n % S.program.slots r)
      have := Nat.pow_le_pow_left (show max r (n % S.program.slots r) + 1 ≤ max S.rings K by omega) 2
      omega
    have barrier {b n : Nat} (inside : n < S.program.rounds b) : 3 * b + 2 ≤ 3 * S.barriers := by
      have := (S.rounds_iff.mp inside).1
      omega
    simp only [id]
    cases job with
    | reserve r n => have := ring ((S.reserve_mem valid).mp done).2.2; simp only [Rings.act, Act.counter, Rings.empty]; omega
    | fill r n => have := ring (S.fill_mem.mp done).2; simp only [Rings.act, Act.counter, Rings.full]; omega
    | take r n => have := ring (S.take_mem.mp done).2; simp only [Rings.act, Act.counter, Rings.full]; omega
    | free r n => have := ring (S.free_mem.mp done).2; simp only [Rings.act, Act.counter, Rings.empty]; omega
    | meet b n => have := barrier (S.meet_mem.1.mp done).2; simp only [Rings.act, Act.counter, Rings.meeting]; omega
    | pass b n => have := barrier (S.meet_mem.2.mp done).2; simp only [Rings.act, Act.counter, Rings.meeting]; omega

end AMDGPU.Pipeline
