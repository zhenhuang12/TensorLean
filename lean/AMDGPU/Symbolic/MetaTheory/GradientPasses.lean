import AMDGPU.Symbolic.MetaTheory.GradientProducts
import AMDGPU.Symbolic.MetaTheory.HalfTiles

/-! What a run of the four waves of a workgroup leaves in LDS, tensor by tensor. -/

noncomputable section

namespace AMDGPU.Symbolic

open Timeline

variable {G : Graph} {events : List Event} {plan : RunPlan} {tables : Fin 4 → NodeTable} {envs : Fin 4 → Env}
  {means : Meaning}

/-- The waves run in one workgroup: after each interval LDS has what all of them stored. -/
structure Together (G : Graph) (events : List Event) (envs : Fin 4 → Env) (start : ℕ) (lds : ℕ → Memory) : Prop where
  starts : ∀ wave, (envs wave).start = start
  memories : ∀ wave, (envs wave).lds = lds
  written : ∀ interval, ∃ (stores : Fin 4 → List Stored) (memory : Memory), Alike stores ∧
    lds (start + interval + 1) = landed stores memory ∧
    ∀ wave, ∀ entry ∈ ldsStoresIn (operations (envs wave) G events) (start + interval), entry ∈ stores wave

/-- The checks of a run in all waves. -/
structure RunPlan.Checks (plan : RunPlan) (G : Graph) (events : List Event) (tables : Fin 4 → NodeTable) : Prop where
  wf : G.Wf
  tidy : plan.tidy = true
  ranges : ∀ wave, (tables wave).tidy = true
  tiles : ∀ wave : Fin 4, plan.ok G events (tables wave) wave = true

theorem RunPlan.Checks.tidy_supply (checks : plan.Checks G events tables) (wave : Fin 4) {supply : Supply}
    (held : supply.held = plan.held) (weights : supply.weights = plan.weights ∨ supply.weights = []) :
    Tidy (tables wave) supply := by
  have tidy := checks.tidy
  unfold RunPlan.tidy at tidy
  rw [Bool.and_eq_true] at tidy
  refine ⟨fun entry listed lane => ?_, fun entry listed => ?_, fun entry listed => ?_⟩
  · have here := List.all_eq_true.mp (List.all_eq_true.mp (checks.ranges wave) entry listed) lane (List.mem_range.mpr lane.isLt)
    rw [force_eq, Bool.and_eq_true, Bool.and_eq_true] at here
    exact ⟨Nat.blt_eq.mp here.1, Nat.eq_of_beq_eq_true here.2.1, Nat.le_of_ble_eq_true here.2.2⟩
  · exact Nat.blt_eq.mp (List.all_eq_true.mp tidy.1 entry (held ▸ listed))
  · rcases weights with same | none
    · exact Nat.blt_eq.mp (List.all_eq_true.mp tidy.2 entry (same ▸ listed))
    · rw [none] at listed; cases listed

/-- What belongs to a tag in the loads, the held registers and the weights of a wave. -/
structure Sourced (G : Graph) (env : Env) (table : NodeTable) (plan : RunPlan) (wave : ℕ) (means : Meaning) (tag : ℕ) :
    Prop where
  loads : ∀ entry ∈ table.loads, entry.2.tensor = tag → ∀ lane : Fin 64, ∀ half < 2,
    means tag (Lanes.lane entry.2.digit lane) ((Lanes.lane entry.2.column lane + entry.2.delta) / 2 + half)
      (G.halfOf env entry.1 lane half)
  held : ∀ entry ∈ plan.held, entry.2.1 = tag → ∀ lane : Fin 64, ∀ half < 2,
    means tag (rightRow wave lane) (16 * (entry.2.2 / 4) + 8 * (lane.val / 32) + 2 * (entry.2.2 % 4) + half)
      (((env.regs.vgpr entry.1)[lane]).extractLsb' (16 * half) 16)
  weights : ∀ entry ∈ plan.weights, entry.2.1 = tag → ∀ lane : Fin 64,
    means tag (leftRow entry.2.2 lane) (rightRow wave lane) (F32.toBf16 .gfx950 (G.value env entry.1 lane))

/-- The tiles of a tag hold what their places say. -/
theorem RunPlan.Checks.hold (checks : plan.Checks G events tables) (transpose : BlockTranspose (device .gfx950))
    (right : ∀ wave, (tables wave).Right G (envs wave)) {start : ℕ} {lds : ℕ → Memory}
    (together : Together G events envs start lds) {tag : ℕ}
    (sourced : ∀ wave : Fin 4, Sourced G (envs wave) (tables wave) plan wave means tag) :
    ∀ stored ∈ plan.tiles, stored.tile.tag = tag → stored.tile.Holds means (lds (start + (stored.interval + 1))) := by
  intro stored listed same
  subst same
  obtain ⟨stores, memory, alike, here, all⟩ := together.written stored.interval
  rw [← Nat.add_assoc, here]
  have each (wave : Fin 4) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (checks.tiles wave) stored listed)
  refine Tile.stored (means := means) right (fun wave => (each wave).1) (fun wave => (each wave).2)
    (fun wave id half small lane place found at_ inside => ?_) alike
    (fun wave entry member => all wave entry (by rwa [together.starts wave] at member)) memory
  refine G.leaf_sound checks.wf (right wave) (checks.tidy_supply wave rfl (.inl rfl)) transpose small lane found inside ?_
  rw [at_]
  exact ⟨(sourced wave).loads, (sourced wave).held, (sourced wave).weights, fun _ none => by cases none⟩

/-- The factors of a tag are what their places say. -/
theorem RunPlan.Checks.supplied (checks : plan.Checks G events tables) (transpose : BlockTranspose (device .gfx950))
    (right : ∀ wave, (tables wave).Right G (envs wave)) {start : ℕ} {lds : ℕ → Memory}
    (together : Together G events envs start lds) {tag : ℕ}
    (sourced : ∀ wave : Fin 4, Sourced G (envs wave) (tables wave) plan wave means tag) (wave : Fin 4) :
    Supplied G (envs wave) (tables wave) plan.factors wave means tag where
  loads := (sourced wave).loads
  held := (sourced wave).held
  weights _ none := by cases none
  tiles entry listed same := by
    obtain ⟨stored, member, rfl⟩ := List.mem_map.mp listed
    rw [together.memories wave, together.starts wave]
    exact checks.hold transpose right together sourced stored member same

theorem RunPlan.Checks.checked (checks : plan.Checks G events tables) (right : ∀ wave, (tables wave).Right G (envs wave))
    (wave : Fin 4) : Checked G (envs wave) (tables wave) plan.factors :=
  ⟨checks.wf, right wave, checks.tidy_supply wave rfl (.inr rfl)⟩

end AMDGPU.Symbolic
