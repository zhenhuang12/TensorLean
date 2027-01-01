import AMDGPU.Lowering.Instr.WarpBarrier
import AMDGPU.Reconstruct.ClaimSpec
import AMDGPU.Semantics.MachineBehaviour

/-! Proofs of the statements in `ClaimSpec`. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

theorem canceling_work_expected : CancelingWorkExpected := by
  intro clusters state work launch
  have facts : (work.map Prod.snd).Nodup ∧ (∀ cluster, cluster ∈ work.map Prod.snd ↔ cluster < clusters ∧ state cluster ≠ .waiting) ∧
      ∀ cluster, state cluster = .started ↔ (cluster, cluster) ∈ work := by
    induction launch with
    | launch => simp
    | @start state work _ cluster inside waiting ih =>
      obtain ⟨once, taken, own⟩ := ih
      refine ⟨?_, fun other => ?_, fun other => ?_⟩
      · rw [List.map_append]
        refine once.append (List.nodup_singleton _) (List.disjoint_singleton.mpr fun member => ?_)
        exact ((taken cluster).mp member).2 waiting
      · by_cases same : other = cluster
        · subst same
          simp [inside]
        · rw [List.map_append, List.mem_append, taken, Function.update_of_ne same]
          simp [same]
      · by_cases same : other = cluster
        · subst same
          simp
        · rw [Function.update_of_ne same, own]
          simp [same]
    | @cancel state work _ runner victim inside running waiting ih =>
      obtain ⟨once, taken, own⟩ := ih
      refine ⟨?_, fun other => ?_, fun other => ?_⟩
      · rw [List.map_append]
        refine once.append (List.nodup_singleton _) (List.disjoint_singleton.mpr fun member => ?_)
        exact ((taken victim).mp member).2 waiting
      · by_cases same : other = victim
        · subst same
          simp [inside]
        · rw [List.map_append, List.mem_append, taken, Function.update_of_ne same]
          simp [same]
      · by_cases same : other = victim
        · subst same
          have different : other ≠ runner := fun equal => by rw [equal, running] at waiting; cases waiting
          have absent : (other, other) ∉ work := fun member => by rw [(own other).mpr member] at waiting; cases waiting
          simp [different, absent]
        · rw [Function.update_of_ne same, own]
          simp [same]
  refine ⟨facts.1, facts.2.1, facts.2.2, fun all => ?_⟩
  refine (List.perm_ext_iff_of_nodup facts.1 List.nodup_range).mpr fun cluster => ?_
  rw [facts.2.1, List.mem_range]
  exact ⟨And.left, fun inside => ⟨inside, all cluster inside⟩⟩

theorem range_filter_lt (count clusters : Nat) : (List.range count).filter (· < clusters) = List.range (min count clusters) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases small : count < clusters
    · rw [min_eq_left (by omega), min_eq_left (by omega), List.range_succ]
      simp [small]
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
      simp [small]

/-- The waves whose claims were in vain. -/
def inVain (clusters : Nat) (claims : List ((Group × Fin waves) × Nat)) : List (Group × Fin waves) :=
  (claims.filter fun claim => clusters ≤ claim.2).map Prod.fst

theorem in_vain_once {clusters : Nat} {claims : List ((Group × Fin waves) × Nat)} (stops : StopsClaiming clusters claims) :
    (inVain clusters claims).Nodup := by
  rw [inVain, List.Nodup, List.pairwise_map, List.pairwise_filter]
  refine List.Pairwise.imp (fun {first later} stop low _ same => ?_) stops
  have := stop same
  simp only [decide_eq_true_eq] at low
  omega

theorem work_and_vain (clusters : Nat) (claims : List ((Group × Fin waves) × Nat)) :
    (workOf clusters claims).length + (inVain clusters claims).length = claims.length := by
  induction claims with
  | nil => rfl
  | cons claim claims ih =>
    simp only [workOf, inVain, List.length_map, List.map_cons, List.filter_cons] at ih ⊢
    by_cases small : claim.2 < clusters
    · have : ¬clusters ≤ claim.2 := by omega
      simp only [small, this, decide_true, decide_false, if_true, List.length_cons, Bool.false_eq_true, if_false]
      omega
    · have : clusters ≤ claim.2 := by omega
      simp only [small, this, decide_true, decide_false, if_true, List.length_cons, Bool.false_eq_true, if_false]
      omega

theorem claims_of_claims_by {program : Program} {place : Nat} {claims : List ((Group × Fin waves) × Nat)} {m : Machine Group waves}
    (by' : ClaimsBy program place claims m) : Claims program place (claims.map Prod.snd) m := by
  induction by' with
  | start zero => exact .start zero
  | other _ step same ih => exact .other ih step same
  | claim _ wave agent _ acts next ih =>
    rw [List.map_append]
    exact .claim ih ((Machine.agent_expected _ _ _ _ _).mpr ⟨agent, acts⟩) next

theorem vain_bound {clusters : Nat} {claimers : List (Group × Fin waves)} {claims : List ((Group × Fin waves) × Nat)}
    (stops : StopsClaiming clusters claims) (only : ∀ claim ∈ claims, claim.1 ∈ claimers) :
    (inVain clusters claims).length ≤ claimers.length := by
  refine ((in_vain_once stops).subperm fun wave member => ?_).length_le
  obtain ⟨claim, inside, same⟩ := List.mem_map.mp member
  rw [← same]
  exact only claim (List.mem_of_mem_filter inside)

theorem numbers_of_claims {program : Program} {place clusters : Nat} {claimers : List (Group × Fin waves)}
    (few : clusters + claimers.length < 2 ^ 32) {claims : List ((Group × Fin waves) × Nat)} {m : Machine Group waves}
    (by' : ClaimsBy program place claims m) (stops : StopsClaiming clusters claims) (only : ∀ claim ∈ claims, claim.1 ∈ claimers) :
    claims.map Prod.snd = List.range claims.length ∧ claims.length ≤ clusters + claimers.length := by
  have bound : ∀ {claims : List ((Group × Fin waves) × Nat)}, claims.map Prod.snd = List.range claims.length →
      StopsClaiming clusters claims → (∀ claim ∈ claims, claim.1 ∈ claimers) → claims.length ≤ clusters + claimers.length := by
    intro claims numbers stops only
    have total := work_and_vain clusters claims
    have vain := vain_bound stops only
    rw [workOf, numbers, range_filter_lt, List.length_range] at total
    omega
  induction by' with
  | start => exact ⟨rfl, Nat.zero_le _⟩
  | other _ _ _ ih => exact ih stops only
  | @claim claims m _ before wave agent completes acts next ih =>
    have old := ih (List.pairwise_append.mp stops).1 fun claim member => only claim (List.mem_append_left _ member)
    have value := (claims_expected _ _ 0 _ _ (claims_of_claims_by before) (by rw [List.length_map]; omega)).2.1
    rw [List.length_map] at value
    have whole : (claims ++ [(wave, counter m place)]).map Prod.snd = List.range (claims ++ [(wave, counter m place)]).length := by
      rw [List.map_append, old.1, List.length_append, List.length_singleton, List.range_succ, value]
      rfl
    exact ⟨whole, bound whole stops only⟩

theorem claimed_work_expected : ClaimedWorkExpected Group waves := by
  intro program place clusters claimers distinct few claims m by' stops only
  obtain ⟨numbers, length⟩ := numbers_of_claims few by' stops only
  have work : workOf clusters claims = List.range (min claims.length clusters) := by rw [workOf, numbers, range_filter_lt]
  refine ⟨claims_of_claims_by by', work, length, fun some' ended => ?_⟩
  have once := in_vain_once stops
  have members : ∀ wave ∈ claimers, wave ∈ inVain clusters claims := fun wave member => by
    obtain ⟨number, inside, high⟩ := ended wave member
    exact List.mem_map.mpr ⟨(wave, number), List.mem_filter.mpr ⟨inside, by simpa using high⟩, rfl⟩
  have least := (distinct.subperm members).length_le
  have most := vain_bound stops only
  have positive := List.length_pos_iff.mpr some'
  have total := work_and_vain clusters claims
  rw [work, List.length_range] at total
  have enough : min claims.length clusters = clusters := by omega
  refine ⟨by omega, fun wave member => ?_, fun state taken launch all => ?_⟩
  · have single := List.count_eq_one_of_mem once (members wave member)
    rw [inVain, List.count, List.countP_map, List.countP_filter, List.countP_eq_length_filter] at single
    rw [← single]
    refine congrArg List.length (List.filter_congr fun claim _ => ?_)
    by_cases same : claim.1 = wave <;> simp [same]
  · have same : (workOf clusters claims).Perm (taken.map Prod.snd) := by
      rw [work, enough]
      exact ((canceling_work_expected _ _ _ launch).2.2.2 all).symm
    exact ⟨same, by rw [same.length_eq, List.length_map]⟩

theorem canceling_extremes_expected : CancelingExtremesExpected := by
  intro clusters some'
  constructor
  · have build : ∀ count ≤ clusters, CancelingLaunch clusters (fun cluster => if cluster < count then .started else .waiting)
        ((List.range count).map fun cluster => (cluster, cluster)) := by
      intro count
      induction count with
      | zero => exact fun _ => by simpa using CancelingLaunch.launch
      | succ count ih =>
        intro inside
        have next := CancelingLaunch.start (ih (by omega)) count (by omega) (by simp)
        rw [List.range_succ, List.map_append]
        refine cast (congrArg (CancelingLaunch clusters · _) (funext fun cluster => ?_)) next
        by_cases same : cluster = count
        · simp [same]
        · rw [Function.update_of_ne same]
          exact if_congr (by omega) rfl rfl
    exact ⟨_, build clusters le_rfl⟩
  · have build : ∀ count, count + 1 ≤ clusters → CancelingLaunch clusters
        (fun cluster => if cluster = 0 then .started else if cluster < count + 1 then .canceled else .waiting)
        ((List.range (count + 1)).map fun cluster => (0, cluster)) := by
      intro count
      induction count with
      | zero =>
        intro inside
        refine cast (congrArg (CancelingLaunch clusters · _) (funext fun cluster => ?_))
          (CancelingLaunch.start CancelingLaunch.launch 0 (by omega) rfl)
        by_cases same : cluster = 0
        · simp [same]
        · rw [Function.update_of_ne same, if_neg same, if_neg (by omega)]
      | succ count ih =>
        intro inside
        have next := CancelingLaunch.cancel (ih (by omega)) 0 (count + 1) (by omega) (by simp) (by simp)
        rw [List.range_succ, List.map_append]
        refine cast (congrArg (CancelingLaunch clusters · _) (funext fun cluster => ?_)) next
        by_cases same : cluster = count + 1
        · subst same
          simp
        · rw [Function.update_of_ne same]
          by_cases first : cluster = 0
          · simp [first]
          · rw [if_neg first, if_neg first]
            exact if_congr (by omega) rfl rfl
    obtain ⟨count, rfl⟩ : ∃ count, clusters = count + 1 := ⟨clusters - 1, by omega⟩
    exact ⟨_, build count le_rfl, fun cluster inside => by simp only [inside, if_true]⟩

end AMDGPU.Pipeline
