import AMDGPU.AITER.BwdPreprocessWaves

/-!
An execution of a workgroup past any number of barriers, evaluated wave by wave. Each wave has one list of steps
for each phase, which is the part of its run between two barriers. LDS has any contents at the start of a phase,
so what the other waves stored there cannot matter, and the evaluation of a wave does not run the others.
-/

namespace AMDGPU.Machine

/-- The wave takes the steps of all phases, writes nothing to global memory, is at a barrier after each phase but
the last, and has the property after the last one. `found` gives the contents of LDS at the start of each phase. -/
def phases (program : Program) (global : Memory) (holds : Wave → Bool) :
    List (List Act) → (Nat → Memory) → Wave → Bool
  | [], _, w => holds w
  | acts :: rest, found, w =>
    match waveRun? program unchecked global (found 0) w acts with
    | none => false
    | some (v, writes) => writes.global.isEmpty &&
      match rest with
      | [] => holds v
      | next :: rest => v.status == .barrier &&
        phases program global holds (next :: rest) (fun phase => found (phase + 1)) { v with status := .running }

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program}

theorem phases_run {g : Group} (positive : 0 < waves) {holds : Fin waves → Wave → Bool} :
    ∀ (count : Nat) (acts : Fin waves → List (List Act)) (start : Machine Group waves),
      (∀ i, (acts i).length = count + 1) →
      (∀ i found, phases program start.global (holds i) (acts i) found (start.wave g i) = true) →
      ∃ schedule m, start.run? program schedule = some m ∧ ∀ i, holds i (m.wave g i) = true := by
  have covers : Hides unchecked fun _ => False := fun _ _ _ _ _ _ _ => id
  intro count
  induction count with
  | zero =>
    intro acts start length each
    let first (i : Fin waves) : List Act := (acts i).headD []
    let lds := ldsAt program first start.global (start.lds g) (start.wave g)
    obtain ⟨schedule, m, _, runs, -, -, taken⟩ := turns_run (program := program) covers (other := start) (g := g)
      ⟨rfl, rfl, fun _ _ => rfl⟩ first (holds := fun i w => holds i w = true) (at_ := fun k => (start.global, lds k)) rfl rfl
      (fun i => by
        have here := each i fun _ => lds i
        obtain ⟨only, same⟩ := List.length_eq_one_iff.mp (length i)
        have firstIs : first i = only := by simp only [first, same, List.headD_cons]
        rw [same] at here
        unfold phases at here
        split at here
        · cases here
        rename_i v writes ran
        simp only [Bool.and_eq_true, List.isEmpty_iff] at here
        rw [← firstIs] at ran
        refine ⟨v, writes, ran, ?_, here.2⟩
        dsimp only
        rw [here.1]
        refine Prod.ext rfl ?_
        simp only [lds, ldsAt] at ran ⊢
        simp only [i.isLt, dite_true, Fin.eta, ran])
      waves le_rfl
    exact ⟨schedule, m, runs, fun i => taken.done i i.isLt⟩
  | succ count ih =>
    intro acts start length each
    let first (i : Fin waves) : List Act := (acts i).headD []
    let lds := ldsAt program first start.global (start.lds g) (start.wave g)
    obtain ⟨before, m, _, runs, -, -, taken⟩ := turns_run (program := program) covers (other := start) (g := g)
      ⟨rfl, rfl, fun _ _ => rfl⟩ first
      (holds := fun i v => v.status = .barrier ∧
        ∀ found, phases program start.global (holds i) (acts i).tail found { v with status := .running } = true)
      (at_ := fun k => (start.global, lds k)) rfl rfl
      (fun i => by
        have more := length i
        match same : acts i with
        | [] => simp [same] at more
        | [_] => simp [same] at more
        | now :: next :: rest =>
          have firstIs : first i = now := by simp only [first, same, List.headD_cons]
          have split (found : Nat → Memory) : ∃ v writes,
              waveRun? program unchecked start.global (found 0) (start.wave g i) now = some (v, writes) ∧
                writes.global = [] ∧ v.status = .barrier ∧
                phases program start.global (holds i) (next :: rest) (fun phase => found (phase + 1))
                  { v with status := .running } = true := by
            have here := each i found
            rw [same] at here
            unfold phases at here
            split at here
            · cases here
            rename_i v writes ran
            simp only [Bool.and_eq_true, List.isEmpty_iff, beq_iff_eq] at here
            exact ⟨v, writes, ran, here.1, here.2.1, here.2.2⟩
          obtain ⟨v, writes, ran, silent, waits, -⟩ := split fun _ => lds i
          refine ⟨v, writes, by rw [firstIs]; exact ran, ?_, waits, fun found => ?_⟩
          · dsimp only
            rw [silent]
            refine Prod.ext rfl ?_
            rw [← firstIs] at ran
            simp only [lds, ldsAt] at ran ⊢
            simp only [i.isLt, dite_true, Fin.eta, ran]
          · obtain ⟨v', writes', ran', -, -, later⟩ := split fun phase => match phase with | 0 => lds i | phase + 1 => found phase
            cases ran.symm.trans ran'
            exact later)
      waves le_rfl
    have opens : (∃ i, (m.wave g i).status = .barrier) ∧ ∀ i, (m.wave g i).status ≠ .running :=
      ⟨⟨⟨0, positive⟩, (taken.done _ positive).1⟩, fun i => by rw [(taken.done i i.isLt).1]; decide⟩
    obtain ⟨after, m', more, good⟩ := ih (fun i => (acts i).tail) (m.openBarrier g)
      (fun i => by rw [List.length_tail, length i]; rfl)
      (fun i found => by
        have here := (taken.done i i.isLt).2 found
        have waveIs : (m.openBarrier g).wave g i = { m.wave g i with status := .running } := by
          simp only [openBarrier, Function.update_self, (taken.done i i.isLt).1, if_true]
        rw [waveIs, show (m.openBarrier g).global = start.global from taken.global]
        exact here)
    refine ⟨before ++ .barrier g :: after, m', ?_, good⟩
    rw [run_append, runs, Option.bind_some]
    simp only [run?, act?, ite_eq_left opens, Option.bind_some, more]

end AMDGPU.Machine
