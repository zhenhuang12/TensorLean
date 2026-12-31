import AMDGPU.AITER.BwdPreprocessCertificate
import AMDGPU.AITER.BwdPreprocessSelectProof

/-!
From the certificates of all code objects to `Shared.ServedOn`. A table lists every proved code object with the
variants and configs that AITER compiles to it. The kernel looks up each served variant and config, so no
launch of the served part is left without a proved code object.
-/

namespace AMDGPU.AITER.BwdPreprocess.Shared

open _root_.AMDGPU.AITER.BwdPreprocess.Select

/-- A proved code object. -/
structure Program (target : Target) where
  uses : List (Variant × Config)
  words : List Nat
  descriptor : List Nat
  kernargs : List (Nat × Nat)
  numWarps : Nat
  shared : Nat
  serves : ServesEach uses target words descriptor kernargs numWarps shared

variable {target : Target}

/-- The place in the table of the code object for a variant and a config. -/
def lookUp (table : List (List (Variant × Config))) (config : Config) (variant : Variant) : Option Nat :=
  table.findIdx? fun uses => uses.any fun use => decide (use.2 = config) && decide (use.1 = variant)

/-- The code object that the table gives for a config and a variant. -/
def programOf (programs : List (Program target)) (config : Config) (variant : Variant) :
    List Nat × List Nat × List (Nat × Nat) × Nat :=
  match (lookUp (programs.map (·.uses)) config variant).bind (programs[·]?) with
  | some program => (program.words, program.descriptor, program.kernargs, program.shared)
  | none => ([], [], [], 0)

/-- Each served variant is in the table for this config. -/
def Listed (table : List (List (Variant × Config))) (config : Config) : Bool :=
  served.all fun variant => (lookUp table config variant).isSome

theorem ServedOn.of_programs {programs : List (Program target)} {table : List (List (Variant × Config))}
    (uses : programs.map (·.uses) = table) (listed : ∀ config ∈ allConfigs target, Listed table config = true) :
    ServedOn target (programOf programs) := by
  intro config known variant member
  have found := List.all_eq_true.mp (listed config known) variant member
  rw [← uses] at found
  obtain ⟨index, place⟩ := Option.isSome_iff_exists.mp found
  have place' := place
  unfold lookUp at place'
  obtain ⟨small, here, -⟩ := List.findIdx?_eq_some_iff_getElem.mp place'
  rw [List.length_map] at small
  simp only [List.getElem_map, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at here
  obtain ⟨use, inUses, rfl, rfl⟩ := here
  have serves := (programs[index].serves use inUses).2.2
  have waves : use.2.numWarps = programs[index].numWarps := serves.1
  unfold programOf
  rw [place, Option.bind_some, List.getElem?_eq_getElem small]
  dsimp only
  rw [waves]
  exact serves

/-- Every call of the served part has a proved code object for each config that the device may use. -/
theorem ServedOn.every_call {program : Config → Variant → List Nat × List Nat × List (Nat × Nat) × Nat}
    (all : ServedOn target program) {l : Launch} (domain : InPtxDomain l.call) (fits : l.call.arguments.Fit)
    (within : l.Within2GB) {cuCount : Nat} {tune : Bool} {config : Config} (use : config ∈ configs target cuCount tune) :
    ∃ variant, select l.call = some variant ∧ variant ∈ served ∧
      let (words, descriptor, kernargs, shared) := program config variant
      Serves Launch.Within2GB variant config target words descriptor kernargs config.numWarps shared := by
  obtain ⟨variant, -, selected⟩ := covers.1 _ domain.toInDomain fits
  have member := (served_exact _ domain fits _ selected).mpr within
  exact ⟨variant, selected, member, all config (covers.2 target cuCount tune config use) variant member⟩

end AMDGPU.AITER.BwdPreprocess.Shared
