import AMDGPU.AITER.BwdPreprocessCheckRounds

/-!
A varlen kernel does not read `max_seqlen_q`, so its checks do not depend on whether `max_seqlen_q` is
compiled in as 1. Only the list of its kernel arguments does.
-/

namespace AMDGPU.AITER.BwdPreprocess.Addresses

open Symbolic Symbolic.Checked

namespace Shape

/-- The shape with another answer to whether `max_seqlen_q` is compiled in as 1. -/
abbrev withLongest (s : Shape) (one : Bool) : Shape := { s with oneLongest := one }

variable {s : Shape} (varlen : s.varlen = true) (one : Bool)
include varlen

theorem wideCount_longest : (s.withLongest one).wideCount = s.wideCount := by
  simp only [wideCount, varlen, ite_true]

theorem guarded_longest (masked : WideMasked) (m : Nat) :
    (s.withLongest one).guarded masked m = s.guarded masked m := by
  delta guarded beyondOne
  rw [wideCount_longest varlen]
  simp only [varlen, Bool.not_true, Bool.and_false, Bool.false_and]
  rfl

theorem wideInputPlace_longest (first : Nat) (masked : WideMasked) :
    (s.withLongest one).wideInputPlace first masked = s.wideInputPlace first masked := by
  delta wideInputPlace
  simp only [guarded_longest varlen]
  rfl

theorem wideDeltaPlace_longest (masked : WideMasked) :
    (s.withLongest one).wideDeltaPlace masked = s.wideDeltaPlace masked := by
  delta wideDeltaPlace
  simp only [guarded_longest varlen]
  rfl

omit varlen in
theorem laneCover_longest (size m d : Nat) (deltas : List Nat) :
    (s.withLongest one).laneCover size m d deltas = s.laneCover size m d deltas := by
  induction deltas with
  | nil => rfl
  | cons extra rest same => simp only [laneCover, same]; rfl

omit varlen in
theorem loadCover_longest (on m d : Nat) (deltas : List Nat) (size : Nat) (lanes : List Nat) :
    (s.withLongest one).loadCover on m d deltas size lanes = s.loadCover on m d deltas size lanes := by
  induction lanes with
  | nil => rfl
  | cons lane rest same => simp only [loadCover, same, laneCover_longest]

omit varlen in
theorem storeCover_longest (on m : Nat) (lanes : List Nat) :
    (s.withLongest one).storeCover on m lanes = s.storeCover on m lanes := by
  induction lanes with
  | nil => rfl
  | cons lane rest same => simp only [storeCover, same]

theorem inputCover_longest (G : Graph) (log : Log (Option Wide)) (low high offset records' : Id)
    (deltas : List Nat) (size : Nat) : (s.withLongest one).inputCover G log low high offset records' deltas size =
      s.inputCover G log low high offset records' deltas size := by
  have cover (first : Nat) : inputCover.cover (s.withLongest one) G log offset deltas size first =
      inputCover.cover s G log offset deltas size first := by
    simp only [inputCover.cover, wideInputPlace_longest varlen, loadCover_longest]
  simp only [inputCover, cover]
  rfl

omit varlen in
theorem pointer_longest (G : Graph) (low high : Id) :
    (s.withLongest one).pointer G low high = s.pointer G low high := rfl

theorem eventCover_longest (G : Graph) (log : Log (Option Wide)) (event : Event) :
    (s.withLongest one).eventCover G log event = s.eventCover G log event := by
  unfold eventCover
  split
  all_goals first
    | exact inputCover_longest varlen one ..
    | simp only [wideDeltaPlace_longest varlen, storeCover_longest, pointer_longest]
    | rfl

theorem eventsCover_longest (G : Graph) (log : Log (Option Wide)) (events : List Event) :
    (s.withLongest one).eventsCover G log events = s.eventsCover G log events := by
  induction events with
  | nil => rfl
  | cons event rest same => simp only [eventsCover, same, eventCover_longest varlen]

omit varlen in
theorem uniform_longest (G : Graph) (wave : Nat) :
    (s.withLongest one).uniform G wave = s.uniform G wave := rfl

theorem waveCover_longest (G : Graph) (events : List Event) (wave : Nat) :
    (s.withLongest one).waveCover G events wave = s.waveCover G events wave :=
  eventsCover_longest varlen one G _ events

theorem Covered.longest {target : Target} {words : List Nat} {last : SymPoint} {events : List Event}
    (covered : s.Covered target words last events) :
    (s.withLongest one).Covered target words last events := by
  obtain ⟨traced, preloaded, ordered, covers, cover, each, joined⟩ := covered
  refine ⟨traced, preloaded, ordered, covers, cover, ?_, joined⟩
  simp only [waveCover_longest varlen]
  exact each

theorem wordPlaces_longest (G : Graph) (log : Log (Option Wide)) (id : Id) :
    (s.withLongest one).wordPlaces G log id = s.wordPlaces G log id := by
  delta wordPlaces
  simp only [wideInputPlace_longest varlen]
  rfl

theorem factor_longest (G : Graph) (log : Log (Option Wide)) (id : Id) :
    (s.withLongest one).factor G log id = s.factor G log id := by
  simp only [factor, wordPlaces_longest varlen]

theorem factors_longest (G : Graph) (log : Log (Option Wide)) :
    (s.withLongest one).factors G log = s.factors G log := by
  simp only [factors, factor_longest varlen]

omit varlen in
theorem isProduct_longest (G : Graph) (factors : Log Factor) (x y lane m d : Nat) :
    (s.withLongest one).isProduct G factors x y lane m d = s.isProduct G factors x y lane m d := rfl

omit varlen in
theorem agrees_longest (G : Graph) (factors : Log Factor) (target : Target) (m fuel : Nat) :
    ∀ (tree : DotTree) (id : Id) (lane : Nat), (s.withLongest one).agrees G factors target m fuel tree id lane =
      s.agrees G factors target m fuel tree id lane := by
  induction fuel with
  | zero => exact fun _ _ _ => rfl
  | succ fuel same => intro tree id lane; simp only [agrees, same, isProduct_longest]

omit varlen in
theorem treesOk_longest (G : Graph) (factors : Log Factor) (target : Target) (tree : DotTree) (rows : List Nat)
    (places : Places) (stores : List (Id × List (Nat × Id))) (wave : Nat) :
    (s.withLongest one).treesOk G factors target tree rows places stores wave =
      s.treesOk G factors target tree rows places stores wave := by
  simp only [treesOk, agrees_longest]

theorem deltaOk_longest (G : Graph) (log : Log (Option Wide)) (bytes : Nat) (rows : List Nat) (places : Places)
    (wave final : Nat) : (s.withLongest one).deltaOk G log bytes rows places wave final =
      s.deltaOk G log bytes rows places wave final := by
  funext event
  unfold deltaOk
  simp only [wideDeltaPlace_longest varlen]

theorem waveReduces_longest (G : Graph) (target : Target) (bytes : Nat) (tree : DotTree) (rows : List Nat)
    (events : List Event) (wave : Nat) : (s.withLongest one).waveReduces G target bytes tree rows events wave =
      s.waveReduces G target bytes tree rows events wave := by
  simp only [waveReduces, uniform_longest, factors_longest varlen, treesOk_longest, deltaOk_longest varlen]

omit varlen in
theorem combines_longest (G : Graph) (factors : Log Factor) (target : Target) (places : Places)
    (reduction : Reduction) (wave limit m fuel : Nat) : ∀ (sum : Nat) (id : Id) (lane : Nat),
    (s.withLongest one).combines G factors target places reduction wave limit m fuel sum id lane =
      s.combines G factors target places reduction wave limit m fuel sum id lane := by
  induction fuel with
  | zero => exact fun _ _ _ => rfl
  | succ fuel same => intro sum id lane; simp only [combines, same, agrees_longest]

omit varlen in
theorem roundReduces_longest (G : Graph) (factors : Log Factor) (target : Target) (places : Places)
    (reduction : Reduction) (round : Round) (events : List Event) (wave : Nat) :
    (s.withLongest one).roundReduces G factors target places reduction round events wave =
      s.roundReduces G factors target places reduction round events wave := by
  simp only [roundReduces, combines_longest]

end Shape

end AMDGPU.AITER.BwdPreprocess.Addresses
