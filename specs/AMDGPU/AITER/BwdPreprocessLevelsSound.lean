import AMDGPU.AITER.BwdPreprocessLevels
import AMDGPU.AITER.BwdPreprocessServe

/-!
What an accepted reduction across barriers says. When an interval begins, each word of its level holds the
partial sum of its row, up to the bits of a NaN. So waves that store to one word store one number, and the
words that the last interval loads are the reduced rows.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked Symbolic.Wide
open _root_.AMDGPU.AITER.BwdPreprocess.Shared (Launch Reduces Serves)
open _root_.AMDGPU.AITER.BwdPreprocess.Select

variable {reduction : Reduction}

theorem Reduction.joined_tree (ok : reduction.joinsOk = true) {sum left right : Nat}
    (h : reduction.joined sum = some (left, right)) {tree : DotTree} (is : reduction.trees[sum]? = some tree) :
    ∃ a b, reduction.trees[left]? = some a ∧ reduction.trees[right]? = some b ∧ tree = .sum a b := by
  unfold joined at h
  split at h
  · rename_i join found
    have here := List.all_eq_true.mp ok join (List.mem_of_find?_eq_some found)
    have same : join.1 = sum := Nat.eq_of_beq_eq_true (by simpa using List.find?_some found)
    have parts := Option.some.inj h
    rw [same, is, parts] at here
    split at here
    · rename_i whole a b isWhole isLeft isRight
      cases isWhole
      exact ⟨a, b, isLeft, isRight, of_decide_eq_true here⟩
    · cases here
  · cases h

/-- A level comes from the round before it. -/
theorem Reduction.at_round {rounds : List Round} (ok : reduction.levelsOk rounds = true) {interval word m sum : Nat}
    (h : reduction.at_ interval word = some (m, sum)) :
    (∃ round ∈ rounds, round.interval + 1 = interval ∧ word < round.words) ∧
      ∃ tree, reduction.trees[sum]? = some tree := by
  unfold at_ at h
  split at h
  · rename_i level found
    have here := List.all_eq_true.mp ok level (List.mem_of_find?_eq_some found)
    have same : level.1 = interval := Nat.eq_of_beq_eq_true (by simpa using List.find?_some found)
    rw [Bool.and_eq_true] at here
    obtain ⟨small, here⟩ := here
    obtain ⟨round, member, here⟩ := List.any_eq_true.mp here
    rw [Bool.and_eq_true] at here
    refine ⟨⟨round, member, (Nat.eq_of_beq_eq_true here.1).trans same, ?_⟩, ?_⟩
    · rw [← Nat.eq_of_beq_eq_true here.2]
      exact (List.getElem?_eq_some_iff.mp h).1
    · exact ⟨_, List.getElem?_eq_getElem (Nat.blt_eq.mp (List.all_eq_true.mp small _ (List.mem_of_getElem? h)))⟩
  · cases h

/-- The entry of a word in a level of whole sums. -/
theorem Reduction.whole_at {interval word fallback : Nat} {sums : List Nat} (ok : reduction.whole interval sums = true)
    (small : word < (reduction.rows interval).length) :
    ∃ sum, reduction.at_ interval word = some ((reduction.rows interval).getD word fallback, sum) ∧
      reduction.sumOf interval ((reduction.rows interval).getD word fallback) = some sum := by
  unfold whole at ok
  unfold rows at small ⊢
  unfold at_
  split at ok
  · rename_i level found
    simp only [found, List.length_map] at small ⊢
    have here := List.all_eq_true.mp ok _ (List.getElem_mem small)
    rw [Bool.and_eq_true] at here
    refine ⟨level.2[word].2, by simp [small], ?_⟩
    have row : (level.2.map (·.1)).getD word fallback = level.2[word].1 := by simp [small]
    rw [row]
    split at here
    · rename_i sum is
      rw [is, Nat.eq_of_beq_eq_true here.2]
    · exact absurd here.2 (by decide)
  · cases ok

/-- Every row has one of the listed orders, and rows without a word have the first one. -/
theorem Reduction.treeOf_reduces {interval : Nat} {sums : List Nat} (ok : reduction.whole interval sums = true)
    (each : ∀ sum ∈ sums, Reduces ((reduction.trees[sum]?).getD (.product 0))) (some : sums ≠ []) (row : Nat) :
    Reduces (reduction.treeOf interval (sums.headD 0) row) := by
  unfold treeOf
  refine each _ ?_
  cases is : reduction.sumOf interval row with
  | none =>
    cases sums with
    | nil => exact absurd rfl some
    | cons first rest => exact List.mem_cons_self
  | some sum =>
    unfold whole at ok
    unfold sumOf at is
    split at ok
    · rename_i level found
      simp only [found] at is
      obtain ⟨word, first, rfl⟩ := Option.map_eq_some_iff.mp is
      have here := List.all_eq_true.mp ok _ (List.mem_of_find?_eq_some first)
      rw [Bool.and_eq_true] at here
      obtain ⟨sum, member, same⟩ := List.any_eq_true.mp here.1
      rwa [Option.getD_some, ← Nat.eq_of_beq_eq_true same]
    · cases ok

namespace Shape

variable {s : Shape} {l : Launch}

section

variable {grid : Grid} {kernargs : List (Nat × Nat)} {kernargBytes : Nat}
  {launch : Symbolic.Launch grid.Group s.waves} {last : SymPoint} {target : Target} {words : List Nat}
  {events : List Event} {places : Places} {rounds : List Round}

open Classical in
/-- The elements of a row as the kernel loads them. A row that is not active counts as zeros. -/
noncomputable def loaded (s : Shape) (l : Launch) (g : Ids) (base : Launch.Row → Nat) (m d : Nat) : Word :=
  if Active s l g m then l.element (base (rowOf (s := s) (g := g) m)) d else 0

theorem Placed.isLoaded (placed : Placed s l kernargs kernargBytes target words launch last events) (g : grid.Group)
    (i : Fin s.waves) (lds : Nat → Memory) {m : Nat} (inside : m < s.preBlock) (id d : Nat) (lane : Fin 64) :
    let G := last.regs.graph
    let factors := s.factors G (G.wides (s.uniform G i))
    (s.isElement G factors 0 id lane m d = true →
      G.value (historyEnv launch g i lds) id lane = s.loaded l (idsOf g) l.outAddress m d) ∧
    (s.isElement G factors 2 id lane m d = true →
      G.value (historyEnv launch g i lds) id lane = s.loaded l (idsOf g) l.dOutAddress m d) := by
  have entry := placed.atEntry g i lds
  have known := wides_known placed.wf (uniform_holds placed.wf placed.small entry)
  have rows := (placed.seen g).rows
  unfold loaded
  by_cases active : Active s l (idsOf g) m
  · obtain ⟨_, out⟩ := (placed.seen g).out _ inside active
    obtain ⟨_, dOut⟩ := (placed.seen g).dOut _ inside active
    rw [if_pos active, if_pos active, ← placed.elements, ← placed.elements]
    exact ⟨isElement_sound placed.wf placed.small entry rows known inside active out,
      isElement_sound placed.wf placed.small entry rows known inside active dOut⟩
  · rw [if_neg active, if_neg active]
    exact ⟨isElement_zero placed.wf placed.small entry rows known inside active,
      isElement_zero placed.wf placed.small entry rows known inside active⟩

/-- The words of a level hold their partial sums when `interval` begins. -/
def LevelHolds (s : Shape) (l : Launch) (target : Target) (reduction : Reduction) (g : Ids) (lds : Nat → Memory)
    (interval : Nat) : Prop :=
  ∀ word m sum tree, reduction.at_ interval word = some (m, sum) → reduction.trees[sum]? = some tree →
    F32.decode ((lds interval).read (4 * word)) = F32.decode (tree.eval target (s.loaded l g l.outAddress m)
      (s.loaded l g l.dOutAddress m))

theorem combines_sound {G : Graph} (wf : G.Wf) {env : Env} (start : env.start = 0) {factors : Log Factor}
    {g : Ids} {wave limit m : Nat} (joins : reduction.joinsOk = true)
    (place : ∀ id, ∀ lane : Fin 64, ∀ address, places.at_ id wave lane = some address →
      (G.value env id lane).toNat = address)
    (first : ∀ id d, ∀ lane : Fin 64, s.isElement G factors 0 id lane m d = true →
      G.value env id lane = s.loaded l g l.outAddress m d)
    (second : ∀ id d, ∀ lane : Fin 64, s.isElement G factors 2 id lane m d = true →
      G.value env id lane = s.loaded l g l.dOutAddress m d)
    (before : ∀ interval < limit, s.LevelHolds l target reduction g env.lds interval) :
    ∀ (fuel sum : Nat) (id : Id) (lane : Fin 64) (tree : DotTree),
      s.combines G factors target places reduction wave limit m fuel sum id lane = true →
      reduction.trees[sum]? = some tree →
        F32.decode (G.value env id lane) = F32.decode (tree.eval target (s.loaded l g l.outAddress m)
          (s.loaded l g l.dOutAddress m)) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; cases h
  | succ fuel step =>
    intro sum id lane tree h is
    unfold combines at h
    split at h
    · rename_i a lane' moves
      obtain ⟨small, same⟩ := source_sound (env := env) wf moves
      rw [same]
      exact step sum a ⟨lane', small⟩ tree h is
    split at h
    · rename_i interval delta address found
      rw [Bool.and_eq_true] at h
      obtain ⟨early, h⟩ := h
      split at h
      · rename_i base at_
        rw [force_eq, Bool.and_eq_true] at h
        obtain ⟨aligned, h⟩ := h
        have aligned := Nat.eq_of_beq_eq_true aligned
        split at h
        · rename_i row sum' entry
          rw [Bool.and_eq_true] at h
          obtain rfl := Nat.eq_of_beq_eq_true h.1
          obtain rfl := Nat.eq_of_beq_eq_true h.2
          rw [Graph.value_of_get env wf found]
          change F32.decode ((env.lds (env.start + interval)).read ((G.value env address lane).toNat + delta)) = _
          rw [start, Nat.zero_add, place _ _ _ at_, ← before interval (Nat.blt_eq.mp early) _ _ _ _ entry is]
          exact congrArg (fun byte => F32.decode ((env.lds interval).read byte)) (by omega)
        · cases h
      · cases h
    · rename_i op args _ _ found
      split at h
      · rename_i left right joined
        obtain ⟨a, b, isLeft, isRight, rfl⟩ := reduction.joined_tree joins joined is
        split at h
        · rename_i target' x y _
          rw [Bool.and_eq_true, decide_eq_true_eq] at h
          obtain ⟨rfl, h⟩ := h
          rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
          rw [Graph.value_of_get env wf found]
          change F32.decode (F32.add target' (G.value env x lane) (G.value env y lane)) = _
          rw [F32.decode_add, DotTree.eval, F32.decode_add]
          rcases h with ⟨one, two⟩ | ⟨one, two⟩
          · rw [step _ _ _ _ one isLeft, step _ _ _ _ two isRight]
          · rw [step _ _ _ _ one isRight, step _ _ _ _ two isLeft, F32.addValue_comm]
        · cases h
      · rw [is] at h
        exact agrees_sound wf first second _ _ _ _ h
    · cases h

/-- What is evaluated for the reduction of a code object with several barriers. -/
structure Reduced (s : Shape) (target : Target) (bytes : Nat) (last : SymPoint) (events : List Event)
    (places : Places) (rounds : List Round) (reduction : Reduction) (sums : List Nat) : Prop where
  numbers : placesOk last.regs.graph Checked.known Checked.depth s.waves places = true
  listed : roundsOk rounds last.regs.graph places s.waves bytes events = true
  joins : reduction.joinsOk = true
  levels : reduction.levelsOk rounds = true
  whole : reduction.whole last.interval sums = true
  reduces : ∀ wave < s.waves, ∀ round ∈ rounds, s.roundReduces last.regs.graph (s.factors last.regs.graph
    (last.regs.graph.wides (s.uniform last.regs.graph wave))) target places reduction round events wave = true

variable {bytes : Nat} {sums : List Nat}

/-- What a lane stores in a round, if the levels before hold. -/
theorem Placed.stored_sum (placed : Placed s l kernargs kernargBytes target words launch last events)
    (reduced : s.Reduced target bytes last events places rounds reduction sums)
    (hold : ∀ g lds, places.Hold last.regs.graph fun i => historyEnv launch g i lds)
    {round : Round} (listed : round ∈ rounds) (g : grid.Group) (lds : Nat → Memory)
    (before : ∀ interval < round.interval + 1, s.LevelHolds l target reduction (idsOf g) lds interval)
    (i : Fin s.waves) (lane : Fin 64) {store : Id × List (Nat × Id)}
    (inStores : store ∈ ldsStores round.interval events) {stored : Nat × Id} (inStore : stored ∈ store.2)
    {start word : Nat} (place : places.at_ store.1 i lane = some start) (address : start + stored.1 = 4 * word) :
    ∃ m sum, reduction.at_ (round.interval + 1) word = some (m, sum) ∧
      ∀ tree, reduction.trees[sum]? = some tree →
        F32.decode (last.regs.graph.value (historyEnv launch g i lds) stored.2 lane) = F32.decode (tree.eval target
          (s.loaded l (idsOf g) l.outAddress m) (s.loaded l (idsOf g) l.dOutAddress m)) := by
  have here := reduced.reduces i i.isLt round listed
  unfold roundReduces at here
  have here := List.all_eq_true.mp (List.all_eq_true.mp here store inStores) lane.val (List.mem_range.mpr lane.isLt)
  rw [force_eq, place] at here
  have here := List.all_eq_true.mp here stored inStore
  rw [address, Nat.mul_div_cancel_left _ (by omega)] at here
  split at here
  · rename_i m sum entry
    rw [Bool.and_eq_true] at here
    have inside := Nat.blt_eq.mp here.1
    have elements := placed.isLoaded g i lds inside
    exact ⟨m, sum, entry, fun tree is => combines_sound placed.wf rfl reduced.joins
      (fun id lane address at_ => hold g lds i lane id address at_)
      (fun id d lane => (elements id d lane).1) (fun id d lane => (elements id d lane).2) before _ _ _ _ _ here.2 is⟩
  · cases here

/-- **Every level holds.** -/
theorem Placed.levels (placed : Placed s l kernargs kernargBytes target words launch last events)
    (reduced : s.Reduced target bytes last events places rounds reduction sums)
    (hold : ∀ g lds, places.Hold last.regs.graph fun i => historyEnv launch g i lds)
    (read : ∀ round ∈ rounds, round.Read places last.regs.graph events launch) (g : grid.Group)
    {lds : Nat → Memory} (lands : Lands launch last.regs.graph events g lds) :
    ∀ interval, s.LevelHolds l target reduction (idsOf g) lds interval := by
  intro interval
  induction interval using Nat.strongRecOn with
  | ind interval before =>
    intro word m sum tree entry is
    obtain ⟨⟨round, listed, rfl, small⟩, -⟩ := reduction.at_round reduced.levels entry
    obtain ⟨i, lane, store, inStores, stored, inStore, start, place, address, value⟩ :=
      read round listed g lds lands word small
    obtain ⟨m', sum', entry', holds⟩ :=
      placed.stored_sum reduced hold listed g lds before i lane inStores inStore place address
    cases entry.symm.trans entry'
    rw [value]
    exact holds tree is

/-- **Several barriers.** Waves that store to one word store one number, and the last interval loads reduced rows. -/
theorem Placed.sums_of_rounds (placed : Placed s l kernargs kernargBytes target words launch last events)
    (reduced : s.Reduced target bytes last events places rounds reduction sums) {access : Access}
    (size : access.ldsBytes = bytes) :
    LdsHistories (Round.shares rounds) places last.regs.graph events launch access ∧
      Sums s l target (reduction.treeOf last.interval (sums.headD 0)) (reduction.rows last.interval) (4 * (reduction.rows last.interval).length) last.interval
        (Round.shares rounds) launch last.regs.graph events := by
  obtain ⟨_, time⟩ := placed.timely
  obtain ⟨histories, each⟩ := rounds_sound placed.wf time reduced.numbers reduced.listed launch access size placed.items
  have levels (g) {lds} (lands : Lands launch last.regs.graph events g lds) :=
    placed.levels reduced histories.hold (fun round member => (each round member).1) g lands
  refine ⟨histories, fun c g interval address joint i a memberA addressA j b memberB addressB => ?_,
    fun g lds lands word small active => ?_⟩
  · obtain ⟨round, listed, -, rfl, word, small, rfl⟩ := joint
    have value {i : Fin s.waves} {entry : Symbolic.Stored}
        (member : entry ∈ historyStores launch last.regs.graph events g (c.1 g) round.interval i)
        (address : entry.address = 4 * word) : ∃ m sum, reduction.at_ (round.interval + 1) word = some (m, sum) ∧
          ∀ tree, reduction.trees[sum]? = some tree → F32.decode entry.value = F32.decode (tree.eval target
            (s.loaded l (idsOf g) l.outAddress m) (s.loaded l (idsOf g) l.dOutAddress m)) := by
      obtain ⟨word', -, lane, store, inStores, stored, inStore, start, place, sum, rfl⟩ :=
        (each round listed).2 g (c.1 g) i entry member
      obtain rfl : word' = word := by dsimp only at address; omega
      exact placed.stored_sum reduced histories.hold listed g (c.1 g) (fun interval _ => levels g (c.2 g) interval)
        i lane inStores inStore place sum
    obtain ⟨m, sum, entry, first⟩ := value memberA addressA
    obtain ⟨m', sum', entry', second⟩ := value memberB addressB
    cases entry.symm.trans entry'
    obtain ⟨-, tree, is⟩ := reduction.at_round reduced.levels entry
    exact Common.sameNumber_of_decode ((first tree is).trans (second tree is).symm)
  · have small : word < (reduction.rows last.interval).length := by omega
    obtain ⟨sum, entry, isSum⟩ := reduction.whole_at (fallback := s.preBlock) reduced.whole small
    obtain ⟨-, tree, is⟩ := reduction.at_round reduced.levels entry
    unfold Reduction.treeOf
    rw [levels g lands last.interval word _ sum tree entry is, isSum, Option.getD_some, is, Option.getD_some]
    have row (base : Launch.Row → Nat) : s.loaded l (idsOf g) base ((reduction.rows last.interval).getD word s.preBlock) =
        l.element (base (rowOf (s := s) (g := idsOf g) ((reduction.rows last.interval).getD word s.preBlock))) :=
      funext fun _ => if_pos active
    rw [row, row]

end

/-- What is evaluated for a code object with several barriers. -/
structure RoundChecks (s : Shape) (target : Target) (words descriptor : List Nat) (kernargs : List (Nat × Nat))
    (kernargBytes shared : Nat) (last : SymPoint) (events : List Event) (places : Places) (rounds : List Round)
    (reduction : Reduction) (sums : List Nat) : Prop extends
    Reduced s target shared last events places rounds reduction sums,
    Common s target words descriptor kernargs kernargBytes shared last events
      (reduction.treeOf last.interval (sums.headD 0)) where
  deltas : ∀ wave < s.waves, events.all (s.deltaOk last.regs.graph (last.regs.graph.wides
    (s.uniform last.regs.graph wave)) (4 * (reduction.rows last.interval).length) (reduction.rows last.interval)
      places wave last.interval) = true

/-- **Several barriers.** A checked code object serves the calls of its variant. -/
theorem RoundChecks.serves {variant : Variant} {config : Config} {preloaded wide : Nat} {target : Target}
    {words descriptor : List Nat} {kernargs : List (Nat × Nat)} {kernargBytes shared : Nat} {last : SymPoint}
    {events : List Event} {places : Places} {rounds : List Round} {sums : List Nat}
    (listed : config ∈ allConfigs target)
    (checks : (of variant config preloaded wide).RoundChecks target words descriptor kernargs kernargBytes shared last
      events places rounds reduction sums) :
    Serves Launch.Within2GB variant config target words descriptor kernargs config.numWarps shared :=
  checks.toCommon.serves listed (fun placed => placed.sums_of_rounds checks.toReduced rfl) checks.deltas

theorem RoundChecks.accepted {target : Target} {words descriptor : List Nat} {kernargs : List (Nat × Nat)}
    {kernargBytes shared : Nat} {last : SymPoint} {events : List Event} {places : Places} {rounds : List Round}
    {sums : List Nat} (checks : s.RoundChecks target words descriptor kernargs kernargBytes shared last
      events places rounds reduction sums) : s.Accepted target words descriptor kernargs kernargBytes shared :=
  ⟨checks.abi, fun {variant config} listed same => by
    rw [← same] at checks
    exact checks.serves listed⟩

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
