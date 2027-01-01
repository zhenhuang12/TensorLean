import AMDGPU.Reconstruct.PipelineWheel
import AMDGPU.Reconstruct.PipelineGearSpec

/-! Proofs of the statements in `PipelineGearSpec`. -/

namespace AMDGPU.Pipeline

open Unroll Listing

theorem turnsOf_add {rate base : Nat} {extra : Int} (low : 0 ≤ rate * base + extra) (n : Nat) :
    turnsOf rate extra (base + n) = turnsOf rate extra base + rate * n := by
  unfold turnsOf
  rw [show (rate : Int) * (base + n : Nat) + extra = (rate * base + extra) + (rate * n : Nat) by push_cast; ring]
  exact Int.toNat_add_nat low _

/-- A run in rounds of `rate` turns. -/
theorem rounds {α : Type} (F : Nat → List α) (first rate : Nat) : ∀ n, (List.range' first (rate * n)).flatMap F =
    (List.range n).flatMap fun t => (List.range' (first + rate * t) rate).flatMap F
  | 0 => by simp
  | n + 1 => by rw [Nat.mul_succ, pieces_add, rounds F first rate n, List.range_succ, List.flatMap_append, List.flatMap_singleton]

namespace Train

variable {T : Train}

structure Even (T : Train) (base : Nat) : Prop where
  turns : ∀ g ∈ T.waves, 0 ≤ g.rate * base + g.extra
  pace : ∀ g ∈ T.waves, g.rate ≠ 0 → ∀ r ∈ g.body, g.pace.getD r.1.counter 0 * g.rate = T.step.getD r.1.counter 0
  post : ∀ g ∈ T.waves, ∀ r ∈ g.post, 0 ≤ r.2 + T.step.getD r.1.counter 0 * base
  phases : ∀ o < max T.phases.length T.step.length, 0 ≤ T.phases.getD o 0 + T.step.getD o 0 * base

theorem even_iff {base : Nat} : T.even base = true ↔ T.Even base := by
  simp only [even, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq, List.mem_range]
  constructor
  · rintro ⟨each, phases⟩
    exact ⟨fun g h => (each g h).1.1, fun g h some_ => (each g h).1.2.resolve_left some_, fun g h => (each g h).2, phases⟩
  · intro h
    exact ⟨fun g mem => ⟨⟨h.turns g mem, or_iff_not_imp_left.2 (h.pace g mem)⟩, h.post g mem⟩, h.phases⟩

theorem toNat_later {n : Int} {step base t : Nat} (low : 0 ≤ n + step * base) : (n + step * (base + t : Nat)).toNat = (n + step * base).toNat + step * t := by
  rw [show n + (step : Int) * (base + t : Nat) = (n + step * base) + (step * t : Nat) by push_cast; ring]
  exact Int.toNat_add_nat low _

/-- From `base` on the lists are those of a period. -/
theorem listing_later {base : Nat} (even : T.Even base) (n : Nat) : T.listing (base + n) = (T.period base).listing n := by
  have waves_ : (T.listing (base + n)).waves = ((T.period base).listing n).waves := by
    simp only [listing, Period.listing, Period.part, period, List.map_map]
    refine List.map_congr_left fun g mem => ?_
    simp only [Function.comp_apply]
    rw [show n + 2 = 1 + n + 1 by omega, pieces_add, pieces_add, turnsOf_add (even.turns g mem), List.append_assoc, List.append_assoc]
    have split : g.run 0 (turnsOf g.rate g.extra base + g.rate * n) = g.run 0 (turnsOf g.rate g.extra base) ++
        (List.range n).flatMap fun t => g.run (turnsOf g.rate g.extra base + g.rate * t) g.rate := by
      unfold Gear.run
      rw [pieces_add, Nat.zero_add, rounds]
    rw [split]
    simp only [List.range'_one, List.flatMap_singleton, Period.chunk, ite_true, List.append_assoc]
    refine congrArg₂ _ rfl (congrArg₂ _ rfl (congrArg₂ _ ?_ ?_))
    · rw [List.range'_eq_map_range, List.flatMap_map]
      refine List.flatMap_congr fun t low => ?_
      have low := List.mem_range.1 low
      unfold Period.chunk
      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
      simp only [Gear.run, Period.shift, List.map_flatMap, List.map_map]
      rw [List.range'_eq_map_range, List.range'_eq_map_range, List.flatMap_map, List.flatMap_map]
      refine List.flatMap_congr fun j small => List.map_congr_left fun r known => ?_
      have := even.pace g mem (by have := List.mem_range.1 small; omega) r known
      simp only [Function.comp_apply, Period.pace]
      rw [← this, show 0 + 1 + t - 1 = t by omega]
      refine Prod.ext rfl ?_
      simp only
      ring
    · rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      simp only [ends, Period.shift, List.map_map]
      refine List.map_congr_left fun r known => ?_
      simp only [Function.comp_apply, Period.pace]
      exact Prod.ext rfl (toNat_later (even.post g mem r known))
  have phases_ : (T.listing (base + n)).phases = ((T.period base).listing n).phases := by
    simp only [listing, Period.listing, Period.part, period, List.length_map, List.length_range]
    rw [Nat.max_eq_left (Nat.le_max_right _ _)]
    refine List.map_congr_left fun o low => ?_
    have low := List.mem_range.1 low
    simp only [Period.pace, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range low, Option.map_some, Option.getD_some]
    have := even.phases o low
    simp only [List.getD_eq_getElem?_getD] at this
    exact toNat_later this
  have whole (L : Listing) : L = ⟨L.waves, L.need, L.phases⟩ := rfl
  rw [whole (T.listing (base + n)), waves_, phases_]
  rfl

end Train

theorem train_expected : TrainExpected := by
  intro T base width ok q pos
  simp only [Train.check, Bool.and_eq_true, Train.even_iff, List.all_eq_true] at ok
  obtain ⟨⟨even, few⟩, many⟩ := ok
  rcases Nat.lt_or_ge q base with low | le
  · exact check_iff.1 (few q (List.mem_range'_1.2 ⟨pos, by omega⟩))
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [Train.listing_later even]
    exact period_expected _ _ many n

theorem train_finishes_expected : TrainFinishesExpected := fun T base width ok q pos => finishes_expected _ _ _ (train_expected T base width ok q pos)

/-! ### Setups with the same copies and actions -/

/-- The separation depends on the program only through the copies and actions of each wave. -/
theorem apart_parts {groups waves : Nat} {S S' : Setup groups waves} (counter : S.counter = S'.counter) (num : S.num = S'.num) (phases : S.phases = S'.phases)
    (parts : ∀ i, (S.wave i).parts = (S'.wave i).parts) : S.listing = S'.listing ∧ S.apartCheck S.listing.sets = S'.apartCheck S'.listing.sets := by
  let L (ps : Fin groups × Fin waves → Copied) (S : Setup groups waves) : Listing :=
    ⟨(List.finRange (groups * waves)).map fun i => ((ps (finProdFinEquiv.symm i)).1.map Prod.snd).zipIdx.map fun entry =>
      (entry.1, (S.num (finProdFinEquiv.symm i)).getD entry.2 0), S.counter.map (·.2.2), S.phases⟩
  let F (ps : Fin groups × Fin waves → Copied) (S : Setup groups waves) : Bool :=
    let site : Fin (L ps S).waves.length ≃ Fin groups × Fin waves := (finCongr (by simp [L])).trans finProdFinEquiv.symm
    let ranges (i : Fin groups × Fin waves) (k : Nat) : List Setup.Range :=
      ((((ps i).1[k]?.map Prod.fst).getD (ps i).2).flatMap fun c => [⟨c.source, c.first, 256, .read⟩, ⟨c.target, c.last, 256, .write⟩]) ++
        ((((ps i).1.map Prod.snd)[k]?).map fun a =>
          (⟨if (S.counters.home a.counter).isSome then .lds else .global, S.counters.place a.counter, 4, .atomic⟩ : Setup.Range)).toList
    let all := (List.finRange (L ps S).waves.length).flatMap fun i =>
      (List.range (((ps (site i)).1.map Prod.snd).length + 1)).map fun k => (i, k, ranges (site i) k)
    let before (a b : Fin (L ps S).waves.length × Nat × List Setup.Range) : Bool := b.2.1 != 0 && (L ps S).before (L ps S).sets (a.1, a.2.1) (b.1, b.2.1 - 1)
    all.all fun a => all.all fun b => a.1 == b.1 || before a b || before b a ||
      a.2.2.all fun x => b.2.2.all fun y => !x.meets ((site a.1).1 == (site b.1).1) y
  have one (S : Setup groups waves) : S.listing = L (fun i => (S.wave i).parts) S := rfl
  have two (S : Setup groups waves) : S.apartCheck S.listing.sets = F (fun i => (S.wave i).parts) S := rfl
  obtain ⟨program, c, wave, pc, facts, n, p⟩ := S
  obtain ⟨program', c', wave', pc', facts', n', p'⟩ := S'
  obtain rfl : c = c' := counter
  obtain rfl : n = n' := num
  obtain rfl : p = p' := phases
  rw [two, two, one, one, show (fun i => (wave i).parts) = fun i => (wave' i).parts from funext parts]
  exact ⟨rfl, rfl⟩

namespace Geared

variable {groups waves : Nat} {W : Geared groups waves}

theorem loop_parts {body : Plain} {index source : Nat} (none : body.parts.2 = []) (turns : Nat) :
    (Plain.loop index source turns body).parts = ((List.range turns).flatMap (fun _ => body.parts.1), []) := by
  have this : Copied.join ([], []) (Copied.join (Plain.loop index source turns body).parts ([], [])) = _ :=
    wheel_parts (pre := .copies []) (post := .copies []) (index := index) (source := source) rfl none turns
  rw [nothing_left, nothing_right] at this
  simpa [Plain.parts] using this

/-- What is asked of the parts of a wave. -/
structure Neat (W : Geared groups waves) : Prop where
  pre : ∀ i, (W.pre i).parts.2 = []
  body : ∀ i body, W.body i = some body → body.parts.2 = []

theorem flat (α : Type) (list : List α) (n : Nat) : (List.range n).flatMap (fun _ => list) = (List.replicate n list).flatten := by
  rw [List.flatMap_def, List.map_const', List.length_range]

theorem launch_parts (neat : W.Neat) (i : Fin groups × Fin waves) (q : Nat) : ((W.launch q).wave i).parts =
    ((W.pre i).parts.1 ++ ((List.replicate (W.turns i q) (((W.body i).map fun p => p.parts.1).getD [])).flatten ++ (W.post i).parts.1), (W.post i).parts.2) := by
  simp only [launch]
  cases known : W.body i with
  | none =>
    have one : (W.pre i).parts = ((W.pre i).parts.1, []) := by rw [← neat.pre i]
    simp only [Plain.parts, Option.map_none, Option.getD_none]
    rw [one, join_act]
    simp
  | some body => simp only [Option.map_some, Option.getD_some]; rw [wheel_parts (neat.pre i) (neat.body i _ known), flat]

theorem wheel_neat (neat : W.Neat) (base : Nat) : (W.wheel base).Neat := by
  constructor <;> intro i <;> simp only [wheel] <;> cases known : W.body i with
  | none => first | exact neat.pre i | rfl
  | some body =>
    have one : (W.pre i).parts = ((W.pre i).parts.1, []) := by rw [← neat.pre i]
    simp only [Plain.parts.eq_3, loop_parts (neat.body i _ known)]
    try rw [one, join_act]

theorem turning_parts (neat : W.Neat) (i : Fin groups × Fin waves) {base : Nat} (low : 0 ≤ W.rate i * base + W.extra i) (n : Nat) :
    (((W.wheel base).turning n).wave i).parts = ((W.launch (base + n)).wave i).parts := by
  have neat' := wheel_neat neat base
  refine (wheel_parts (neat'.pre i) (neat'.body i) n).trans ?_
  rw [launch_parts neat]
  refine Prod.ext ?_ rfl
  simp only [wheel]
  cases known : W.body i with
  | none => simp [Plain.parts, flat]
  | some body =>
    have one : (W.pre i).parts = ((W.pre i).parts.1, []) := by rw [← neat.pre i]
    simp only [Plain.parts.eq_3, loop_parts (neat.body i _ known), Option.map_some, Option.getD_some]
    rw [one, join_act]
    simp only [flat, turns]
    rw [turnsOf_add low, List.replicate_add, List.flatten_append, List.append_assoc]
    have rounds : ∀ n, (List.replicate n (List.replicate (W.rate i) body.parts.1).flatten).flatten = (List.replicate (W.rate i * n) body.parts.1).flatten := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ', List.flatten_append, ih, Nat.mul_succ, List.replicate_add, List.flatten_append]; simp
    rw [rounds]
    simp only [List.append_assoc]

/-! ### The lists -/

theorem train_wave (k : Fin (groups * waves)) : W.train.waves[k.val]? = some (W.gear (finProdFinEquiv.symm k)) := by
  have get : (List.finRange (groups * waves))[k.val]? = some k := by
    rw [List.getElem?_eq_getElem (by simp), List.getElem_finRange]; rfl
  simp only [train, List.getElem?_map, get, Option.map_some]

theorem run_fst (i : Fin groups × Fin waves) (first size : Nat) : ((W.gear i).run first size).map Prod.fst =
    ((List.replicate size (((W.body i).map fun p => p.parts.1).getD [])).flatten).map Prod.snd := by
  have same : (W.gear i).body.map Prod.fst = (((W.body i).map fun p => p.parts.1).getD []).map Prod.snd := by
    simp only [gear]
    cases W.body i with
    | none => rfl
    | some body => exact Wheel.rows_fst ..
  rw [Gear.run, List.map_flatMap, ← flat, List.map_flatMap, List.range'_eq_map_range, List.flatMap_map]
  refine List.flatMap_congr fun j _ => ?_
  rw [List.map_map, ← same]
  rfl

theorem post_fst (i : Fin groups × Fin waves) (q : Nat) : (W.train.ends q (W.gear i).post).map Prod.fst = (W.post i).acts := by
  simp only [Train.ends, gear, List.map_map]
  exact List.zipIdx_map_fst ..

theorem listing_fst (neat : W.Neat) (i : Fin groups × Fin waves) (q : Nat) :
    ((W.gear i).pre ++ (W.gear i).run 0 (turnsOf (W.gear i).rate (W.gear i).extra q) ++ W.train.ends q (W.gear i).post).map Prod.fst = ((W.launch q).wave i).acts := by
  rw [Plain.acts, launch_parts neat, List.map_append, List.map_append, post_fst, run_fst, List.map_append, List.map_append, List.append_assoc]
  exact congrArg₂ _ (Wheel.rows_fst ..) rfl

theorem launch_listing (neat : W.Neat) (q : Nat) : (W.launch q).listing = W.train.listing q := by
  have waves_ : (W.launch q).listing.waves = (W.train.listing q).waves := by
    refine List.ext_getElem? fun n => ?_
    by_cases low : n < groups * waves
    · have get : (List.finRange (groups * waves))[n]? = some ⟨n, low⟩ := by
        rw [List.getElem?_eq_getElem (by simpa using low), List.getElem_finRange]; rfl
      have wave := congrArg (Option.map fun g : Gear => g.pre ++ g.run 0 (turnsOf g.rate g.extra q) ++ W.train.ends q g.post) (train_wave (W := W) ⟨n, low⟩)
      rw [← List.getElem?_map] at wave
      change (W.train.listing q).waves[n]? = _ at wave
      rw [wave]
      have acts := listing_fst neat (finProdFinEquiv.symm ⟨n, low⟩) q
      have num : (W.launch q).num (finProdFinEquiv.symm ⟨n, low⟩) = ((W.train.listing q).waves.getD n []).map Prod.snd := by
        simp only [launch, Equiv.apply_symm_apply]
      simp only [Setup.listing, List.getElem?_map, get, Option.map_some, num, ← acts, List.getD_eq_getElem?_getD, wave, Option.getD_some, Option.some.injEq]
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_map] using Wheel.zip_back _
    · rw [List.getElem?_eq_none (by simpa [Setup.listing] using Nat.le_of_not_lt low),
        List.getElem?_eq_none (by simpa [Train.listing, train] using Nat.le_of_not_lt low)]
  have rest : (W.launch q).listing = ⟨(W.launch q).listing.waves, (W.train.listing q).need, (W.train.listing q).phases⟩ := rfl
  rw [rest, waves_]

theorem wheel_period (neat : W.Neat) (base : Nat) : (W.wheel base).period = W.train.period base := by
  have same : ∀ (p : Plain) (rows : Rows), rows.map Prod.fst = p.acts → p.rows (rows.map Prod.snd) = rows := by
    intro p rows h
    rw [Plain.rows, ← h]
    exact Wheel.zip_back rows
  have waves_ : (W.wheel base).period.waves = (W.train.period base).waves := by
    simp only [Wheel.period, Train.period, train, List.map_map]
    refine List.map_congr_left fun k _ => ?_
    simp only [Function.comp_apply]
    generalize finProdFinEquiv.symm k = i
    congr 1
    · refine same _ _ ?_
      rw [List.map_append, run_fst]
      simp only [wheel]
      cases known : W.body i with
      | none => simp [gear, Wheel.rows_fst]
      | some body =>
        have one : (W.pre i).parts = ((W.pre i).parts.1, []) := by rw [← neat.pre i]
        simp only [Plain.acts, Plain.parts.eq_3, loop_parts (neat.body i _ known), Option.map_some, Option.getD_some]
        rw [one, join_act, List.map_append, flat]
        exact congrArg₂ _ (Wheel.rows_fst ..) rfl
    · refine same _ _ ?_
      rw [run_fst]
      simp only [wheel]
      cases known : W.body i with
      | none => simp [Plain.acts, Plain.parts]
      | some body => simp only [Plain.acts, loop_parts (neat.body i _ known), Option.map_some, Option.getD_some, flat]
    · exact same _ _ (post_fst i base)
  have rest : (W.wheel base).period = ⟨(W.wheel base).period.waves, (W.train.period base).step, (W.train.period base).need, (W.train.period base).phases⟩ := rfl
  rw [rest, waves_]

theorem right_of_check {base width : Nat} (ok : W.check base width = true) {q : Nat} (pos : 1 ≤ q) (small : ∀ i, W.turns i q < 2 ^ 32) : (W.launch q).Right := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at ok
  obtain ⟨⟨⟨⟨fits, all⟩, plan⟩, few⟩, many⟩ := ok
  have each (i : Fin groups × Fin waves) := all i ⟨i.1, i.2, rfl⟩
  simp only [waveCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, good_iff, lays_iff, agree_iff, List.isEmpty_iff] at each
  have neat : W.Neat := by
    refine ⟨fun i => (each i).1.1.1.1.2, fun i body known => ?_⟩
    have := (each i).1.2
    simp only [known, Bool.and_eq_true, List.isEmpty_iff] at this
    exact this.2
  have even : W.train.Even base := by
    simp only [Train.check, Bool.and_eq_true, Train.even_iff] at plan
    exact plan.1.1
  have scheduled : (W.launch q).listing.model.Scheduled (W.launch q).listing.plan := by
    rw [launch_listing neat]; exact train_expected _ _ _ plan q pos
  have apart : (W.launch q).apartCheck (W.launch q).listing.sets = true := by
    rcases Nat.lt_or_ge q base with low | le
    · exact few q (List.mem_range'_1.2 ⟨pos, by omega⟩)
    · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le le
      have period : (W.wheel base).period.check width = true := by
        rw [wheel_period neat]
        simp only [Train.check, Bool.and_eq_true] at plan
        exact plan.2
      have num : ((W.wheel base).turning n).num = (W.launch (base + n)).num := by
        funext i
        simp only [Wheel.turning, launch, wheel_period neat, Train.listing_later even]
      have phases : ((W.wheel base).turning n).phases = (W.launch (base + n)).phases := by
        simp only [Wheel.turning, launch, wheel_period neat, Train.listing_later even]
      have turns (i : Fin groups × Fin waves) : 0 ≤ W.rate i * base + W.extra i := by
        have := List.mem_iff_getElem?.2 ⟨_, train_wave (W := W) (finProdFinEquiv i)⟩
        rw [Equiv.symm_apply_apply] at this
        exact even.turns _ this
      rw [← (apart_parts (S := (W.wheel base).turning n) (S' := W.launch (base + n)) rfl num phases fun i => turning_parts neat i (turns i) n).2]
      exact apart_iff.2 (Wheel.apart_of (wheel_neat neat base) period many n)
  refine ⟨counters_iff.1 fits, fun i fact mem => ?_, fun i => ?_, fun i => ?_, fun i => ?_, scheduled, apart_iff.1 apart⟩
  · have old := (each i).1.1.1.1.1.1
    have new := (each i).1.2
    simp only [launch] at mem
    cases known : W.body i with
    | none => rw [known] at mem; exact old fact mem
    | some body =>
      rw [known] at mem
      simp only [known, Bool.and_eq_true, decide_eq_true_eq] at new
      rcases List.mem_cons.1 mem with rfl | mem
      · exact new.1.1.1.1.1.1.1
      · exact old fact mem
  · have old := (each i).1.1.1.1.1.2
    have new := (each i).1.2
    simp only [launch]
    cases known : W.body i with
    | none => exact old
    | some body =>
      simp only [known, Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem] at new
      exact old.cons (by simpa using new.1.1.1.1.1.1.2)
  · have pre := (each i).1.1.1.2
    have post := (each i).1.1.2
    have new := (each i).1.2
    simp only [launch]
    cases known : W.body i with
    | none => exact ⟨pre, post⟩
    | some body =>
      simp only [known, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, good_iff] at new
      obtain ⟨⟨⟨⟨⟨⟨⟨_, _⟩, low, high⟩, other⟩, free⟩, good⟩, ⟨one, two⟩, three⟩, _⟩ := new
      refine ⟨pre.add _ one, ⟨low, high, List.not_mem_nil, ?_, List.mem_cons_self, small i, good.add _ two⟩, post.add _ three⟩
      change W.index i ∉ (W.source i, _).1 :: (W.facts i).map Prod.fst
      exact fun mem => (List.mem_cons.1 mem).elim other fun mem => free (by simpa using mem)
  · have laid := (each i).2
    simp only [launch] at laid ⊢
    cases known : W.body i with
    | none => rw [known] at laid; exact laid
    | some body => rw [known] at laid; exact laid

end Geared

theorem geared_expected : GearedExpected := fun _ _ _ _ _ ok _ pos small => Geared.right_of_check ok pos small

theorem geared_ends_expected : GearedEndsExpected := fun _ _ _ _ _ ok _ pos small _ begins => right_ends (Geared.right_of_check ok pos small) begins

theorem geared_begins_expected : GearedBeginsExpected := fun _ _ _ _ _ ok _ pos small => right_starts (Geared.right_of_check ok pos small)

theorem train_cases_expected : TrainCasesExpected := ⟨by decide +kernel, by decide +kernel, by decide +kernel⟩

/-- The parts of a check, one evaluation for each. -/
theorem Geared.check_of_parts {groups waves : Nat} {W : Geared groups waves} {base width : Nat} (counters : (W.launch 0).countersCheck = true)
    (each : ((List.finRange groups).flatMap fun g => (List.finRange waves).map fun i => (g, i)).all W.waveCheck = true)
    (train : W.train.check base width = true)
    (few : (List.range' 1 (base - 1)).all (fun q => (W.launch q).apartCheck (W.launch q).listing.sets) = true)
    (apart : (W.wheel base).period.apartCheck (W.wheel base).duty width = true) : W.check base width = true := by
  simp only [check, counters, each, train, few, apart, Bool.and_self]

theorem Geared.check_of_race {groups waves : Nat} {W : Geared groups waves} {base width : Nat}
    (race : (W.wheel base).period.apartCheck (W.wheel base).duty width = false) : W.check base width = false := by
  simp only [check, race, Bool.and_false]

theorem map_getElem?_of_getD {α β : Type} {f : α → β} {value : β} {list : List α} {k : Nat} {default : α} (inside : k < list.length)
    (ok : f (list.getD k default) = value) : list[k]?.map f = some value := by
  rw [List.getElem?_eq_getElem inside, Option.map_some, ← ok, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside, Option.getD_some]

theorem accepted_geared_0 : (acceptedGeared.getD 0 sampleGeared).check 1 2 = true :=
  Geared.check_of_parts (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem accepted_geared_1 : (acceptedGeared.getD 1 sampleGeared).check 1 2 = true :=
  Geared.check_of_parts (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem accepted_geared_2 : (acceptedGeared.getD 2 sampleGeared).check 1 2 = true :=
  Geared.check_of_parts (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem accepted_geared_3 : (acceptedGeared.getD 3 sampleGeared).check 1 2 = true :=
  Geared.check_of_parts (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

theorem accepted_geared : acceptedGeared.map (·.check 1 2) = List.replicate 4 true := by
  refine map_eq_replicate_of_parts (by decide +kernel) fun k small => ?_
  match k, small with
  | 0, _ => exact map_getElem?_of_getD (by decide +kernel) accepted_geared_0
  | 1, _ => exact map_getElem?_of_getD (by decide +kernel) accepted_geared_1
  | 2, _ => exact map_getElem?_of_getD (by decide +kernel) accepted_geared_2
  | 3, _ => exact map_getElem?_of_getD (by decide +kernel) accepted_geared_3

/-- Only the comparison of the copies refuses this example. -/
theorem refused_geared_race : (refusedGeared.getD 10 sampleGeared).check 1 2 = false :=
  Geared.check_of_race (by decide +kernel)

theorem refused_geared : refusedGeared.map (·.check 1 2) = List.replicate 13 false := by
  refine map_eq_replicate_of_parts (by decide +kernel) fun k small => ?_
  match k, small with
  | 0, _ => decide +kernel
  | 1, _ => decide +kernel
  | 2, _ => decide +kernel
  | 3, _ => decide +kernel
  | 4, _ => decide +kernel
  | 5, _ => decide +kernel
  | 6, _ => decide +kernel
  | 7, _ => decide +kernel
  | 8, _ => decide +kernel
  | 9, _ => decide +kernel
  | 10, _ => exact map_getElem?_of_getD (by decide +kernel) refused_geared_race
  | 11, _ => decide +kernel
  | 12, _ => decide +kernel

theorem geared_cases_expected : GearedCasesExpected :=
  ⟨accepted_geared, refused_geared, by decide +kernel, by decide +kernel⟩

theorem geared_runs_expected : GearedRunsExpected := by
  intro groups waves W base width ok q pos small
  have right := Geared.right_of_check ok pos small
  exact ⟨right_starts right, fun _ begins => right_ends right begins, right.scheduled,
    (finishes_expected _ _ _ right.scheduled).1, fun run n => bounded_expected _ _ run n⟩

theorem sample_turns (i : Fin 1 × Fin 2) (q : Nat) : sampleGeared.turns i q = if i.2 = 0 then 2 * q - 1 else q := by
  obtain ⟨a, b⟩ := i
  fin_cases b
  · show (((2 : Nat) * q + (-1 : Int) : Int)).toNat = 2 * q - 1
    omega
  · show (((1 : Nat) * q + (0 : Int) : Int)).toNat = q
    omega

theorem sample_runs_expected : SampleRunsExpected := by
  have ok : sampleGeared.check 1 2 = true := accepted_geared_0
  refine ⟨fun q pos small => ?_, fun all => ?_, ?_⟩
  · have runs := geared_runs_expected 1 2 sampleGeared 1 2 ok q pos fun i => by rw [sample_turns]; split <;> omega
    exact ⟨runs.1, runs.2.1⟩
  · have := all (0, 0)
    rw [sample_turns] at this
    simp at this
  · show [((4 : Nat), BitVec.ofNat 32 (sampleGeared.turns (0, 0) (2 ^ 31 + 1)))] = _
    rw [sample_turns]; rfl

end AMDGPU.Pipeline
