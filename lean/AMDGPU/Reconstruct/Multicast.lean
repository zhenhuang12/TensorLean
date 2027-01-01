import AMDGPU.Reconstruct.MulticastSpec
import AMDGPU.Reconstruct.RemoteCode

/-! Proof for the multicast of an answer. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {program : Program} {g : Group} {i : Fin waves}
  {live : Nat → Prop} {run : Nat → Machine Group waves} {lane : Fin 64} {ends : Prop}

namespace RemoteRegs

variable {c : RemoteRegs} {p : RemotePlaces}

/-- At step `m` the workgroup that asks has its answer, and `sent` was raised at step `s`, when the buffer had the answer. -/
structure Spread (p : RemotePlaces) (run : Nat → Machine Group waves) (total : Nat → Nat) (g : Group) (place clusters expected round from' claim m s : Nat) : Prop where
  after : from' ≤ claim
  takes : TakesNumber run place claim
  gets : GetsAnswer run g p place clusters expected claim m
  filled : Filled p run total (answerWord clusters (counter (run claim) place)) round claim m s

theorem multicasts {place clusters expected pc stop k round : Nat} {total : Nat → Nat} (apart : c.Apart) (wantBelow : c.want < execReg) (legal : Legal p)
    (same : p.src = p.dst) (four : p.words = 4) (placeFits : place + 4 ≤ 2 ^ 64) (clustersFit : clusters < 2 ^ 32)
    (awayBuffer : place + 4 ≤ p.buffer ∨ p.buffer + 16 ≤ place) (awaySent : place + 4 ≤ p.sent ∨ p.sent + 4 ≤ place)
    (placed : PlacedAt program pc (c.request place clusters p.dst p.bar ++ c.send p) stop) (steps : ∀ k, (run k).Step program (run (k + 1)))
    (alone : Alone live (fun space byte => Words .lds p.src p.words space byte ∨ Words .global p.buffer p.words space byte ∨
      WordAt .global p.sent space byte) g i run k)
    (rests : Rests g i pc (run k)) (ready : c.Ready ((run k).wave g i).regs lane) (limit : LaneIs ((run k).wave g i).regs c.limit lane (phaseLimit expected))
    (totals : Totals run p.sent total) (sent : total k = round) (clean : Clean run k .global place)
    (buffer : ∀ w < p.words, Clean run 0 .global (p.buffer + 4 * w)) :
    Course program g i run k stop (fun m => Lives live k m → total m = round ∨ ∃ claim s, Spread p run total g place clusters expected round k claim m s) ends fun m =>
      Rests g i stop (run m) ∧ (Lives live k m → ∃ claim s, Spread p run total g place clusters expected round k claim m s) := by
  obtain ⟨middle, asking, sending⟩ := placed.split
  have low := sending.rises
  have dstFits := legal.dst
  have barFits := legal.bar
  have away := legal.apart'
  rw [four] at dstFits away
  have still : ∀ m, Stay live (fun space byte => space = .global ∧ (Words .lds p.src p.words space byte ∨ Words .global p.buffer p.words space byte ∨
      WordAt .global p.sent space byte)) g run k m → Lives live k m → total m = round := fun m stay lives =>
    (totals.still stay.le fun q after before => congrArg BitVec.toNat (stay.read (space := .global) (place := p.sent)
      (fun x less => ⟨rfl, .inr (.inr ⟨rfl, by omega, by omega⟩)⟩) after before (lives.part le_rfl before))).trans sent
  refine Course.append ((requests (ends := ends) apart wantBelow placeFits (by omega) barFits away clustersFit asking steps alone
    (fun byte inside => .inl ⟨rfl, by have := inside.2.1; omega, by have := inside.2.2; omega⟩) (fun byte inside => ?_) rests ready limit clean).weaken
      (fun _ _ there => there) fun m _ stay lives => .inl (still m stay lives)) low fun k₁ after₁ there => ?_
  · rcases inside with inside | inside | inside
    · exact absurd inside.1 (by decide)
    · have := inside.2.1
      have := inside.2.2
      omega
    · have := inside.2.1
      have := inside.2.2
      omega
  obtain ⟨rests₁, ready₁, stay₁, answer⟩ := there
  have spread : ∀ m, Lives live k m → k₁ ≤ m → ∀ s, Filled p run total (fun w => ((run k₁).lds g).read (p.src + 4 * w)) round k₁ m s →
      ∃ claim s, Spread p run total g place clusters expected round k claim m s := by
    intro m lives upto s filled
    obtain ⟨claim, t, from_, later, before, lds, number, other, arrival, words⟩ := answer (lives.part le_rfl upto)
    have order := filled.order
    refine ⟨claim, s, from_, ⟨lds, number, other⟩, ⟨t, later, by omega, arrival, fun word small => (words word small).1⟩, ⟨⟨by omega, order.2⟩, fun j low high => ?_, ?_, filled.next⟩⟩
    · rcases Nat.lt_or_ge j k₁ with early | late
      · exact still j ⟨by omega, fun q a b l => stay₁.all q a (by omega) l⟩ (lives.part le_rfl (by omega))
      · exact filled.before j late high
    · intro j low high w small
      rw [filled.after j low high w small, same]
      exact (words w (by omega)).2
  refine (sends apart legal sending steps (alone.later after₁) rests₁ ready₁ totals (k := k₁) (round := total k₁) rfl buffer).weaken (fun m upto there => ⟨there.1, fun lives => ?_⟩)
    fun m upto there lives => ?_
  · have start := still k₁ stay₁ (lives.part le_rfl upto)
    obtain ⟨s, filled⟩ := there.2 (lives.part after₁ le_rfl)
    exact spread m lives upto s (start ▸ filled)
  · have start := still k₁ stay₁ (lives.part le_rfl upto)
    rcases there (lives.part after₁ le_rfl) with quiet | ⟨s, filled⟩
    · exact .inl (quiet.trans start)
    · exact .inr (spread m lives upto s (start ▸ filled))

/-- The step that raises `sent` is the only one. -/
theorem Spread.once {total : Nat → Nat} (totals : Totals run p.sent total) {place clusters expected round from' claim m s claim' m' s' : Nat}
    (first : Spread p run total g place clusters expected round from' claim m s) (second : Spread p run total g place clusters expected round from' claim' m' s') : s = s' := by
  have a := first.filled.next
  have b := second.filled.next
  have a' := first.filled.before s (Nat.le_of_lt first.filled.order.1) le_rfl
  have b' := second.filled.before s' (Nat.le_of_lt second.filled.order.1) le_rfl
  rcases Nat.lt_trichotomy s s' with less | same | more
  · have := totals.up (a := s + 1) (b := s') less
    omega
  · exact same
  · have := totals.up (a := s' + 1) (b := s) more
    omega

end RemoteRegs

open RemoteRegs in
theorem multicast_expected : MulticastExpected Group waves := by
  classical
  intro program run c p g i lane place clusters expected round from' pc stop total Receiver _ who regs lanes phases goTake pcTake stopTake positive steps legal same four
    placeFits clustersFit awayBuffer awaySent apart wantBelow placed rests ready limit clean takes
  let spread (claim m : Nat) : Prop := ∃ s, Spread p run total g place clusters expected round from' claim m s
  obtain ⟨one⟩ := ‹Nonempty Receiver›
  have rules := (takes one).2.2.2.2.2.2
  have totals := rules.totals
  have send := Course.strip (ends := True) positive (multicasts apart wantBelow legal same four placeFits clustersFit awayBuffer awaySent placed steps rules.sends
    rests ready limit totals rules.sent clean rules.buffer)
  obtain ⟨claim, only⟩ : ∃ claim, ∀ claim' m, spread claim' m → ∃ m₀ ≤ m, spread claim m₀ := by
    by_cases some_ : ∃ m claim, spread claim m
    · obtain ⟨claim, holds⟩ := Nat.find_spec some_
      exact ⟨claim, fun claim' m there => ⟨_, Nat.find_min' some_ ⟨claim', there⟩, holds⟩⟩
    · exact ⟨0, fun claim' m there => absurd ⟨m, claim', there⟩ some_⟩
  have gets : ∀ m₀ m, m₀ ≤ m → spread claim m₀ → from' ≤ claim ∧ TakesNumber run place claim ∧ GetsAnswer run g p place clusters expected claim m :=
    fun m₀ m upto ⟨s, there⟩ => ⟨there.after, there.takes, let ⟨t, a, b, rest⟩ := there.gets; ⟨t, a, by omega, rest⟩⟩
  have take : ∀ r, Course program (who r).1 (who r).2 run (goTake r) (stopTake r) (fun _ => True) (∃ reached, ∀ j, reached ≤ j → round + 1 ≤ total j) fun b =>
      Rests (who r).1 (who r).2 (stopTake r) (run b) ∧ from' ≤ claim ∧ TakesNumber run place claim ∧
        GetsAnswer run (who r).1 p place clusters (phases r) claim b := by
    intro r
    obtain ⟨apart', receiving, restsTake, readyTake, limitTake, want, rules'⟩ := takes r
    have late : ∀ j, round + 1 ≤ total j → from' < j := fun j some_ => by
      by_contra early
      have := totals.up (a := j) (b := from') (by omega)
      have := rules.sent
      omega
    have known : ∀ j, round + 1 ≤ total j → ∃ m₀ ≤ j, spread claim m₀ := fun j some_ => by
      rcases send.safe j (Nat.le_of_lt (late j some_)) with ⟨b, -, before, -, claim', s, there⟩ | ⟨-, early | ⟨claim', s, there⟩⟩
      · obtain ⟨m₀, upto, first⟩ := only claim' b ⟨s, there⟩
        exact ⟨m₀, by omega, first⟩
      · omega
      · exact only claim' j ⟨s, there⟩
    have reads : ∀ j, goTake r ≤ j → round + 1 ≤ total j → Lives (NotYet (who r).1 (who r).2 run (goTake r) (stopTake r)) (goTake r) j →
        ∀ w < p.words, (run j).global.read (p.buffer + 4 * w) = answerWord clusters (counter (run claim) place) w := fun j _ some_ lives w small => by
      obtain ⟨m₀, upto, s₀, first⟩ := known j some_
      have start := first.filled.after (s₀ + 1) (by omega) (by have := first.filled.order; omega) w small
      rcases send.safe j (Nat.le_of_lt (late j some_)) with ⟨b, -, before, restsSend, claim', s, there⟩ | ⟨-, early | ⟨claim', s, there⟩⟩
      · cases first.once totals there
        have order := there.filled.order
        have here := (there.filled.after b order.2 le_rfl w small).trans (there.filled.after (s₀ + 1) (by omega) (by omega) w small).symm
        have past : from' < b := by have := there.after; omega
        have all : ∀ q, b ≤ q → q ≤ j → (run q).global.read (p.buffer + 4 * w) = (run b).global.read (p.buffer + 4 * w) := fun q from_ => by
          induction q, from_ using Nat.le_induction with
          | base => exact fun _ => rfl
          | succ q from_ step =>
            intro upto
            exact (rules'.held q b past from_ restsSend (fun b' low high => lives q (by omega) (by omega) b' low high) w small).trans (step (by omega))
        exact (all j before le_rfl).trans (here.trans start)
      · omega
      · cases first.once totals there
        have order := there.filled.order
        exact ((there.filled.after j order.2 le_rfl w small).trans (there.filled.after (s₀ + 1) (by omega) (by omega) w small).symm).trans start
    refine (Course.strip (during := fun _ => True) (ends := ∃ reached, ∀ j, reached ≤ j → round + 1 ≤ total j) positive
      ((receives apart' legal receiving steps rules'.takes restsTake readyTake limitTake want totals rules'.near reads rules'.buffer).weaken (fun _ _ there => there)
        (fun _ _ _ _ => trivial) fun ⟨never, reached, all⟩ => ⟨max reached (goTake r), fun j after => ⟨all j (by omega), rules'.near j (by omega) (never j (by omega))⟩⟩)).weaken
      (fun b _ ⟨rests', t, from_, before, some_, step, data⟩ => ?_) fun _ _ _ => trivial
    obtain ⟨m₀, upto, first⟩ := known t some_
    have there := gets m₀ t upto first
    obtain ⟨s₀, whole⟩ := first
    have order := whole.filled.order
    exact ⟨rests', there.1, there.2.1, t, by omega, before, step, fun w small => data w (by omega)⟩
  refine ⟨claim, ?_, ?_, ?_⟩
  · intro k after
    refine (send.safe k after).imp (fun ⟨b, _, before, there⟩ => ?_) fun inside => inside.1.1
    obtain ⟨claim', s, there'⟩ := there.2
    obtain ⟨m₀, upto, first⟩ := only claim' b ⟨s, there'⟩
    exact ⟨b, before, there.1, gets m₀ b upto first⟩
  · exact fun r k after => ((take r).safe k after).imp (fun ⟨b, _, before, there⟩ => ⟨b, before, there⟩) fun inside => inside.1.1
  · intro fair
    obtain ⟨b, low, restsSend, claim', s, there⟩ := send.fair fair trivial
    obtain ⟨m₀, upto, first⟩ := only claim' b ⟨s, there⟩
    refine ⟨⟨b, restsSend, gets m₀ b upto first⟩, fun r => ?_⟩
    obtain ⟨b', -, done⟩ := (take r).fair fair ⟨s + 1, fun j after => there.filled.next.ge.trans (totals.up after)⟩
    exact ⟨b', done⟩

end AMDGPU.Lowering.Rows
