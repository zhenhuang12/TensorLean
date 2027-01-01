import AMDGPU.Lowering.Instr.AmongSpec
import AMDGPU.Lowering.Instr.PhaseSpec

/-!
The mbarrier instructions and `cp.async.mbarrier.arrive` as whole rows, on the LDS word of `PhaseSpec`. Other waves
arrive at the same barrier in between. So a row names the state `before` in which its atomic operation takes effect and
the state `after` that step.
-/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- An operation of the wave takes effect in one step, from `before` to `after`, at some time from `start` to `m`. -/
def Takes (program : Program) (start m before after : Machine Group waves) : Prop :=
  start.Reachable program before ∧ before.Step program after ∧ after.Reachable program m

/-- `count` arrivals, one after the other. -/
def Phase.arrivals (p : Phase) (count : Nat) : Phase := (Phase.arrive · 1)^[count] p

def activeCount (r : Regs) : Nat := ((List.finRange 64).filter fun lane => r.exec[lane]).length

/-- Wait for every earlier operation, then arrive. `dst` gets the word before each arrival. -/
def arriveCode (dst : Option Nat) (limit addr : Nat) : List Instr :=
  [waitAll, .atomic .inc dst (.lds addr 0) limit 0, waitAll]

/-- `mbarrier.arrive`, `cp.async.mbarrier.arrive` and the arrivals of `tcgen05.commit` and of a finished bulk copy. The
wave starts with any operations outstanding, such as copies. All of them are complete in `before`. In one step the
barrier gets one arrival for each active lane, in some order. A lane gets the state before its own arrival: its phase
number is odd exactly when the word is at least the expected count. The registers of the row are not targets of the
outstanding operations. -/
def ArriveRowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (dst : Option Nat) (limit addr place expected pc stop : Nat), PlacedAt program pc (arriveCode dst limit addr) stop →
    (start.wave g i).status = .running → (start.wave g i).pc = pc →
    let r := (start.wave g i).regs
    (∀ op ∈ (start.wave g i).outstanding, ∀ (q : Regs) views, (q.setAll (op.loaded views)).exec = q.exec ∧
      ∀ register ∈ [limit, addr], (q.setAll (op.loaded views)).vgpr register = q.vgpr register) →
    (∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr limit)[lane] = phaseLimit expected ∧ (r.vgpr addr)[lane].toNat = place) →
    Reaches program g i own start 3 stop fun m =>
      ∃ before after, Takes program start m before after ∧ (before.wave g i).outstanding.length = 1 ∧
        (∀ p : Phase, p.Valid → p.tx = 0 → p.expected = expected → ((before.lds g).read place).toNat = p.word →
          ((after.lds g).read place).toNat = (p.arrivals (activeCount r)).word ∧
          ∀ register, dst = some register → ∃ turn : Fin 64 → Nat,
            (∀ a b : Fin 64, r.exec[a] = true → r.exec[b] = true → turn a = turn b → a = b) ∧
            ∀ lane : Fin 64, r.exec[lane] = true → turn lane < activeCount r ∧
              let state := p.arrivals (turn lane)
              (((m.wave g i).regs.vgpr register)[lane]).toNat = state.word ∧
                (expected ≤ (((m.wave g i).regs.vgpr register)[lane]).toNat ↔ state.number % 2 = 1)) ∧
        (∀ byte, byte < place ∨ place + 4 ≤ byte → after.lds g byte = before.lds g byte) ∧
        (∀ h, h ≠ g → after.lds h = before.lds h) ∧ after.global = before.global

/-- `mbarrier.init`: the word gets 0, which is the fresh barrier. Lanes that take part have different addresses, since
`mbarrier.init` of a live barrier is undefined. -/
def InitRowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves) (addr zero : Nat),
    let r := (start.wave g i).regs
    let place (lane : Fin 64) := ((r.vgpr addr)[lane]).toNat
    (∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr zero)[lane] = 0 ∧ place lane % 8 = 0 ∧ ∀ k < 4, own .lds (place lane + k)) →
    (∀ a b : Fin 64, r.exec[a] = true → r.exec[b] = true → a ≠ b → place a ≠ place b) →
    Performs program g i own [.store 1 zero (.lds addr 0), waitAll] start fun m =>
      (∀ lane : Fin 64, r.exec[lane] = true → ∀ expected, ((m.lds g).read (place lane)).toNat = (Phase.init expected).word) ∧
      (∀ byte, own .lds byte → (∀ lane : Fin 64, r.exec[lane] = true → byte < place lane ∨ place lane + 4 ≤ byte) →
        m.lds g byte = start.lds g byte) ∧
      (∀ byte, own .global byte → m.global byte = start.global byte) ∧ Keeps r (m.wave g i).regs [] []

/-- Read the word by an atomic operation, and compare the parity of its phase with the operand. The result is the
predicate `p`. Temporaries: `value`, `odd`, and four SGPR pairs from `s`. -/
def testCode (blank addr value odd p s : Nat) (expected parity : VSrc) : List Instr :=
  [.atomic .add (some value) (.lds addr 0) blank 0, waitAll] ++
    [.vcmp (.u32 .le) s expected (.vgpr value), .vop2 .and odd (.scalar (.lit 1)) parity,
      .vcmp (.u32 .ne) (s + 2) (.vgpr odd) (.scalar (.lit 0)), .sop64 .xor (s + 4) (.reg s) (.reg (s + 2)),
      .sand64 (s + 6) (.reg (s + 4)) (.reg execReg), .sop64 .andn2 p (.reg p) (.reg execReg), .sop64 .or p (.reg p) (.reg (s + 6))]

/-- `mbarrier.try_wait.parity` and `mbarrier.test_wait.parity`. -/
def TestRowExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (blank addr value odd p s place : Nat) (expected parity : VSrc), s + 8 ≤ execReg → p + 1 < execReg →
    (p + 1 < s ∨ s + 8 ≤ p) → value ≠ odd → (∀ source ∈ [expected, parity], source ≠ .vgpr value ∧ source ≠ .vgpr odd ∧
      ∀ index : Nat, source = .scalar (.reg index) → index < s) →
    let r := (start.wave g i).regs
    (∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr blank)[lane] = 0 ∧ ((r.vgpr addr)[lane]).toNat = place) →
    Performs program g i own (testCode blank addr value odd p s expected parity) start fun m =>
      (∃ before after, Takes program start m before after ∧ after.lds = before.lds ∧ after.global = before.global ∧
        ∀ phase : Phase, phase.Valid → phase.tx = 0 → ((before.lds g).read place).toNat = phase.word →
          ∀ lane : Fin 64, r.exec[lane] = true → (r.vsrc lane expected).toNat = phase.expected →
            (m.wave g i).regs.mask p lane = phase.complete (r.vsrc lane parity).toNat) ∧
      (∀ lane : Fin 64, r.exec[lane] = false → (m.wave g i).regs.mask p lane = r.mask p lane) ∧ OwnSame own g start m ∧
      Keeps r (m.wave g i).regs [value, odd] ([p, p + 1] ++ (List.range 8).map (s + ·))

/-- The end of a wait for outstanding operations: `s_waitcnt` passes with nothing outstanding, from any start. -/
def SettleExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (keep : Regs → Prop) (pc size : Nat), program pc = some (waitAll, size) →
    (start.wave g i).status = .running → (start.wave g i).pc = pc → keep (start.wave g i).regs →
    (∀ op ∈ (start.wave g i).outstanding, ∀ (q : Regs) views, keep q → keep (q.setAll (op.loaded views))) →
    Reaches program g i own start 1 (pc + size) fun m => keep (m.wave g i).regs

/-- `cp.async.mbarrier.arrive` without `.noinc` first raises the pending count, so that its own arrival does not count
toward the arrivals of the phase. -/
def Phase.announce (p : Phase) : Phase := { p with pending := p.pending + 1 }

/-- `cp.async.mbarrier.arrive.shared.b64` without `.noinc`: the row is the wait for the copies, and the barrier gets
nothing. The wave starts with any operations outstanding. The wait ends in one step, from `before` to `after`, in which
memory does not change. All the copies are complete in `before`. PTX may raise the count and arrive in that same step,
which leaves the phase as it was: `arrive` does not complete it, because the phase is open. An arrival that PTX makes after
this instruction then also comes after the copies here. -/
def AnnouncedArrivalExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves)
    (keep : Regs → Prop) (place pc stop : Nat), PlacedAt program pc [waitAll] stop →
    (start.wave g i).status = .running → (start.wave g i).pc = pc → keep (start.wave g i).regs →
    (∀ op ∈ (start.wave g i).outstanding, ∀ (q : Regs) views, keep q → keep (q.setAll (op.loaded views))) →
    Reaches program g i own start 1 stop fun m =>
      keep (m.wave g i).regs ∧
      ∃ before after, Takes program start m before after ∧ (before.wave g i).outstanding = [] ∧
        after.lds = before.lds ∧ after.global = before.global ∧
        ∀ p : Phase, p.Valid → p.announce.arrive 1 = p ∧
          (((before.lds g).read place).toNat = p.word → ((after.lds g).read place).toNat = (p.announce.arrive 1).word)

end AMDGPU.Lowering.Rows
