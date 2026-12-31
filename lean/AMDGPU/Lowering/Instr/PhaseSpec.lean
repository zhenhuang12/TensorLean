import AMDGPU.Lowering.Instr.MemoryRowsSpec

/-!
The mbarrier of PTX as one word of LDS. The ISA has no such object. `DS_INC_U32` with the limit
`2 e - 1` counts arrivals modulo `2 e`, where `e` is the number of arrivals of a phase. The word then
holds the parity of the phase, which is all that `mbarrier.try_wait.parity` shows, and the arrivals so far.

A transaction count tells the barrier about bytes that a copy engine still has to write. Without such an
engine the wave that asked for the copy performs it, waits for its stores and arrives after that.
-/

namespace AMDGPU.Lowering.Rows

/-- An mbarrier, with the fields of `PtxSem.Semantics.MBar`. -/
structure Phase where
  number : Nat
  pending : Nat
  expected : Nat
  tx : Int
  deriving DecidableEq, Repr

namespace Phase

def init (count : Nat) : Phase := ⟨0, count, count, 0⟩

/-- A phase ends when no arrival and no byte is missing. -/
def close (p : Phase) : Phase :=
  if p.pending = 0 ∧ p.tx = 0 then { p with number := p.number + 1, pending := p.expected } else p

def arrive (p : Phase) (count : Nat) : Phase := close { p with pending := p.pending - count }
def expectTx (p : Phase) (bytes : Nat) : Phase := { p with tx := p.tx + bytes }
def completeTx (p : Phase) (bytes : Nat) : Phase := close { p with tx := p.tx - bytes }

/-- What `mbarrier.try_wait.parity` returns. -/
def complete (p : Phase) (parity : Nat) : Bool := p.number % 2 != parity % 2

/-- A phase that can be reached, within the bounds of PTX. -/
structure Valid (p : Phase) : Prop where
  open_ : 0 < p.pending
  most : p.pending ≤ p.expected
  small : p.expected ≤ 2 ^ 20 - 1

/-- The word that stands for the phase. -/
def word (p : Phase) : Nat := p.number % 2 * p.expected + (p.expected - p.pending)

end Phase

/-- The limit of `DS_INC_U32`. -/
def phaseLimit (expected : Nat) : Word := BitVec.ofNat 32 (2 * expected - 1)

/-- A fresh barrier is the word 0. One turn of the atomic is one arrival, and an arrival with a count is as
many arrivals. The word is at least `e` where the phase is odd. -/
def PhaseWordExpected : Prop :=
  ∀ p : Phase, p.Valid → p.tx = 0 →
    (Phase.init p.expected).Valid ∧ (Phase.init p.expected).word = 0 ∧
    (p.arrive 1).Valid ∧ (p.arrive 1).tx = 0 ∧ (p.arrive 1).expected = p.expected ∧
    (∀ old : Word, old.toNat = p.word →
      (AtomicOp.inc.eval old (phaseLimit p.expected) 0).toNat = (p.arrive 1).word) ∧
    (∀ count, 0 < count → count ≤ p.pending → p.arrive count = (Phase.arrive · 1)^[count] p) ∧
    ∀ parity, p.complete parity = ((decide (p.expected ≤ p.word)).toNat != parity % 2)

/-- `mbarrier.arrive` of all active lanes, in any order: nothing in LDS changes but the word. -/
def PhaseArriveExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (limit addr place next : Nat) (p : Phase), p.Valid → p.tx = 0 →
    (∀ lane : Fin 64, r.exec[lane] = true →
      (r.vgpr limit)[lane] = phaseLimit p.expected ∧ (r.vgpr addr)[lane].toNat = place) →
    ∃ op, (Instr.atomic .inc none (.lds addr 0) limit 0).effect r next = .memory .lgkm op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g op result → ((m.lds g).read place).toNat = p.word →
        let m' := m.complete g i op rest result
        ((m'.lds g).read place).toNat =
            ((Phase.arrive · 1)^[((List.finRange 64).filter fun lane => r.exec[lane]).length] p).word ∧
          (∀ byte, byte < place ∨ place + 4 ≤ byte → m'.lds g byte = m.lds g byte) ∧
          (∀ h, h ≠ g → m'.lds h = m.lds h) ∧ m'.global = m.global ∧ Keeps rest.regs (m'.wave g i).regs [] []

/-- `mbarrier.try_wait.parity` reads the word by an atomic that adds 0, so the value is the current one even
while other arrivals are outstanding. Memory does not change. -/
def PhaseTestExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (r : Regs) (blank addr dst place next : Nat),
    (∀ lane : Fin 64, r.exec[lane] = true → (r.vgpr blank)[lane] = 0 ∧ (r.vgpr addr)[lane].toNat = place) →
    ∃ op, (Instr.atomic .add (some dst) (.lds addr 0) blank 0).effect r next = .memory .lgkm op ∧
      ∀ (m : Machine Group waves) (g : Group) (i : Fin waves) (rest : Wave) (result : Completion),
        m.Allows g op result →
        let m' := m.complete g i op rest result
        (∀ lane : Fin 64, ((m'.wave g i).regs.vgpr dst)[lane] =
          if r.exec[lane] then (m.lds g).read place else (rest.regs.vgpr dst)[lane]) ∧
        m'.lds = m.lds ∧ m'.global = m.global ∧ Keeps rest.regs (m'.wave g i).regs [dst] []

/-- `asked` holds the sizes of the copies that were announced by `arrive.expect_tx` and are not done. The
barrier `q` on the AMD side misses one arrival more for each of them. -/
structure Deferred (p q : Phase) (asked : List Nat) : Prop where
  number : q.number = p.number
  expected : q.expected = p.expected
  pending : q.pending = p.pending + asked.length
  tx : p.tx = (asked.sum : Nat)
  none : q.tx = 0
  sizes : ∀ bytes ∈ asked, 0 < bytes
  valid : q.Valid

/-- Arriving after the bytes are written gives the phases that `arrive.expect_tx` and the end of the copy give:
nothing happens when a copy is announced, and its end is one arrival. -/
def DeferredArrivalExpected : Prop :=
  ∀ (p q : Phase) (asked : List Nat), Deferred p q asked →
    (∀ bytes, 0 < bytes → 0 < p.pending → Deferred ((p.expectTx bytes).arrive 1) q (bytes :: asked)) ∧
    (∀ bytes ∈ asked, Deferred (p.completeTx bytes) (q.arrive 1) (asked.erase bytes)) ∧
    (0 < p.pending → Deferred (p.arrive 1) (q.arrive 1) asked) ∧
    ∀ parity, q.complete parity = p.complete parity

end AMDGPU.Lowering.Rows
