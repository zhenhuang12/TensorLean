import AMDGPU.Reconstruct.HandOffSpec
import AMDGPU.Reconstruct.NumberedCodeSpec

/-! Expected statement for `barrier.sync id` without a thread count in a whole run of a workgroup. `NumberedBarrierExpected` takes as
premises what the words count and that the numbers of the warps are close. Here both are proved, from how the program uses the words: only
the code of the barrier changes them, and a warp that has ended uses the barrier no more. The run is then an execution of the barrier of
PTX. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-- The registers of one use of the barrier whose words begin at `base` of LDS. -/
structure WarpRegs.At (c : WarpRegs) (base : Nat) : Prop where
  apart : c.Apart
  base : c.base = base
  space : c.space = .lds

/-- At step `k` the wave is in the code `code`, which it began at step `from'`. -/
def InCode (program : Program) (run : Nat → Machine Group waves) (g : Group) (i : Fin waves) (base : Nat) (code : WarpRegs → List Instr)
    (from' k : Nat) : Prop :=
  ∃ (c : WarpRegs) (pc stop : Nat) (lane : Fin 64), c.At base ∧ PlacedAt program pc (code c) stop ∧ Rests g i pc (run from') ∧
    c.toWordRegs.Ready ((run from').wave g i).regs lane ∧ from' ≤ k ∧ NotYet g i run from' stop k

/-- The word of a warp. -/
def barWord (run : Nat → Machine Group waves) (g : Group) (base n warp : Nat) : Nat := (((run n).lds g).read (base + 4 * warp)).toNat

/-- The word of a warp stays in step `n`. -/
def SameWord (run : Nat → Machine Group waves) (g : Group) (base n warp : Nat) : Prop :=
  ∀ byte, base + 4 * warp ≤ byte → byte < base + 4 * warp + 4 → (run (n + 1)).lds g byte = (run n).lds g byte

/-- Only the code of the barrier changes the words at `base`. The warp `warp` is in the wave `site warp`, which may have other warps too. Barriers
with other words, and any other memory, do not matter here. -/
structure BarrierWords (program : Program) (run : Nat → Machine Group waves) (g : Group) (base warps : Nat) (site : Nat → Fin waves) : Prop where
  steps : Machine.Trace program run
  positive : Positive program
  some : 0 < warps
  bound : base + 4 * warps ≤ 2 ^ 32
  start : ∀ warp < warps, barWord run g base 0 warp = 0
  /-- A step leaves all words, or it is one of a wave that is in the code of one of its warps, and it leaves the words of the other warps. -/
  own : ∀ n, (∀ warp < warps, SameWord run g base n warp) ∨
    ∃ warp < warps, (∃ from', InCode program run g (site warp) base (·.arrive warps warp) from' n ∨
        InCode program run g (site warp) base (·.leave warp) from' n) ∧
      (∀ other < warps, other ≠ warp → SameWord run g base n other) ∧ (run (n + 1)).wave g (site warp) ≠ (run n).wave g (site warp)

/-- A run in which the workgroup uses the words at `base` as a barrier. -/
structure NumberedRun (program : Program) (run : Nat → Machine Group waves) (g : Group) (base warps : Nat) (site : Nat → Fin waves) : Prop extends
    BarrierWords program run g base warps site where
  /-- A warp that has ended, whose word is odd, does not begin the code again. -/
  last : ∀ n, ∀ warp < warps, InCode program run g (site warp) base (·.arrive warps warp) n n ∨
    InCode program run g (site warp) base (·.leave warp) n n → barWord run g base n warp % 2 = 0
  /-- A warp ends only behind the code for that. Between this code and `s_endpgm` stands only the same code for other barriers and other warps. -/
  ends : ∀ n, ∀ warp < warps, ((run n).wave g (site warp)).status = .done → ∃ (c : WarpRegs) (pc middle stop size from' : Nat) (lane : Fin 64)
    (rest : List (WarpRegs × Nat)), c.At base ∧ PlacedAt program pc (c.leave warp) middle ∧
      PlacedAt program middle (rest.flatMap fun next => next.1.leave next.2) stop ∧ program stop = Option.some (.endpgm, size) ∧ from' ≤ n ∧
      Rests g (site warp) pc (run from') ∧ c.toWordRegs.Ready ((run from').wave g (site warp)).regs lane

/-- The warp arrives in step `t`. A warp that has arrived in the round before changes nothing. -/
def ArrivesIn (warps : Nat) (rounds : Nat → WarpRound) (warp t : Nat) : Prop :=
  rounds (t + 1) = (rounds t).arrive warps warp ∨ warp ∈ (rounds t).arrived ∧ rounds (t + 1) = rounds t

/-- `rounds` is the barrier of PTX at each step of the run. -/
structure BarrierRun (program : Program) (run : Nat → Machine Group waves) (g : Group) (base warps : Nat) (site : Nat → Fin waves)
    (rounds : Nat → WarpRound) : Prop where
  start : rounds 0 = {}
  /-- It changes only by an arrival of a warp that is in the code of the arrival, and by the end of a warp that is in the code for that. -/
  moves : ∀ n, rounds (n + 1) = rounds n ∨ ∃ warp < warps, warp ∉ (rounds n).ended ∧ ∃ from',
    (InCode program run g (site warp) base (·.arrive warps warp) from' n ∧ rounds (n + 1) = (rounds n).arrive warps warp) ∨
      (InCode program run g (site warp) base (·.leave warp) from' n ∧ rounds (n + 1) = (rounds n).exit warps warp)
  /-- When a round ends, each warp has arrived in it or has ended. The code for that begins with no operation of the wave outstanding. -/
  full : ∀ n, (rounds n).number < (rounds (n + 1)).number → ∀ warp < warps, ∃ s ≤ n, ∃ from',
    (InCode program run g (site warp) base (·.arrive warps warp) from' s ∧ (rounds s).number = (rounds n).number ∧
        rounds (s + 1) = (rounds s).arrive warps warp) ∨
      (InCode program run g (site warp) base (·.leave warp) from' s ∧ rounds (s + 1) = (rounds s).exit warps warp)
  /-- The arrival alone. The warp arrives in one step, and in a fair run it gets past the code. Two warps of one wave arrive one after the other in this way,
  before they wait together. -/
  arrival : ∀ warp < warps, ∀ (c : WarpRegs) (from' pc stop : Nat) (lane : Fin 64), c.At base →
    PlacedAt program pc (c.arrive warps warp) stop → Rests g (site warp) pc (run from') →
    c.toWordRegs.Ready ((run from').wave g (site warp)).regs lane →
    let past (n : Nat) : Prop := Rests g (site warp) stop (run n) ∧
      c.Kept ((run from').wave g (site warp)).regs ((run n).wave g (site warp)).regs ∧ ∃ t, from' ≤ t ∧ t < n ∧ ArrivesIn warps rounds warp t
    (∀ n, from' ≤ n → (∃ b ≤ n, past b) ∨ ((run n).wave g (site warp)).status = .running) ∧ (Machine.Fair program run → ∃ n, past n)
  /-- A warp in `barrier.sync` arrives in one step, and it is in the code until it is past it, when the round in which it arrived has ended. In a
  fair run it gets past it, if that round ends. -/
  sync : ∀ warp < warps, ∀ (c : WarpRegs) (from' pc top stop : Nat) (lane : Fin 64), c.At base →
    PlacedAt program pc (c.arrive warps warp) top → c.Waits program (List.range warps) top stop → Rests g (site warp) pc (run from') →
    c.toWordRegs.Ready ((run from').wave g (site warp)).regs lane →
    let past (n : Nat) : Prop := Rests g (site warp) stop (run n) ∧
      c.Kept ((run from').wave g (site warp)).regs ((run n).wave g (site warp)).regs ∧
      ∃ t, from' ≤ t ∧ t < n ∧ ArrivesIn warps rounds warp t ∧ (rounds t).number < (rounds n).number
    (∀ n, from' ≤ n → (∃ b ≤ n, past b) ∨ ((run n).wave g (site warp)).status = .running) ∧
    (Machine.Fair program run →
      (∀ t, from' ≤ t → NotYet g (site warp) run from' stop t → ArrivesIn warps rounds warp t → ∃ later, (rounds t).number < (rounds later).number) →
      ∃ n, past n)
  /-- A warp that ends is in a fair run past the code for that, and has then ended for the barrier. -/
  exit : ∀ warp < warps, ∀ (c : WarpRegs) (from' pc stop : Nat) (lane : Fin 64), c.At base → PlacedAt program pc (c.leave warp) stop →
    Rests g (site warp) pc (run from') → c.toWordRegs.Ready ((run from').wave g (site warp)).regs lane →
    let past (n : Nat) : Prop := Rests g (site warp) stop (run n) ∧ warp ∈ (rounds n).ended
    (∀ n, from' ≤ n → (∃ b ≤ n, past b) ∨ ((run n).wave g (site warp)).status = .running) ∧ (Machine.Fair program run → ∃ n, past n)
  /-- Each wave that has ended has ended for the barrier too. -/
  done : ∀ n, ∀ warp < warps, ((run n).wave g (site warp)).status = .done → warp ∈ (rounds n).ended

/-- Every run that uses the words as a barrier is an execution of the barrier of PTX. A run with several barriers is one for each of them. -/
def NumberedRunExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (g : Group) (base warps : Nat) (site : Nat → Fin waves),
    NumberedRun program run g base warps site → ∃ rounds : Nat → WarpRound, BarrierRun program run g base warps site rounds

/-- Two warps in one wave, as in a workgroup with more than 16 warps. The wave arrives for the one and then for the other, and waits once for both. It is in
this code until it is past it, when the rounds of both arrivals have ended. In a fair run it gets past it, if the round of the second arrival ends. -/
def SharedWaveExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (g : Group) (base warps : Nat) (site : Nat → Fin waves) (rounds : Nat → WarpRound),
    BarrierRun program run g base warps site rounds →
    ∀ one < warps, ∀ two < warps, site one = site two → ∀ (c : WarpRegs) (from' pc middle top stop : Nat) (lane : Fin 64), c.At base →
      PlacedAt program pc (c.arrive warps one) middle → PlacedAt program middle (c.arrive warps two) top →
      c.Waits program (List.range warps) top stop → Rests g (site one) pc (run from') →
      c.toWordRegs.Ready ((run from').wave g (site one)).regs lane →
      let past (n : Nat) : Prop := Rests g (site one) stop (run n) ∧
        c.Kept ((run from').wave g (site one)).regs ((run n).wave g (site one)).regs ∧
        ∃ s t, from' ≤ s ∧ s < t ∧ t < n ∧ ArrivesIn warps rounds one s ∧ ArrivesIn warps rounds two t ∧
          (rounds s).number < (rounds n).number ∧ (rounds t).number < (rounds n).number
      (∀ n, from' ≤ n → (∃ b ≤ n, past b) ∨ ((run n).wave g (site one)).status = .running) ∧
      (Machine.Fair program run →
        (∀ k t, from' ≤ k → k ≤ t → Rests g (site one) middle (run k) → NotYet g (site one) run k stop t → ArrivesIn warps rounds two t →
          ∃ later, (rounds t).number < (rounds later).number) → ∃ n, past n)

end AMDGPU.Lowering.Rows
