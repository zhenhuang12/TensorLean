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

/-- A run in which the workgroup uses the words at `base` as a barrier. The warp `warp` is the wave `site warp`. -/
structure NumberedRun (program : Program) (run : Nat → Machine Group waves) (g : Group) (base warps : Nat) (site : Nat → Fin waves) : Prop where
  steps : Machine.Trace program run
  positive : Positive program
  some : 0 < warps
  bound : base + 4 * warps ≤ 2 ^ 32
  apart : ∀ a < warps, ∀ b < warps, site a = site b → a = b
  start : ∀ warp < warps, barWord run g base 0 warp = 0
  /-- An operation leaves the word of a warp, unless it belongs to the code of the barrier that this warp is in. -/
  own : ∀ n i, ∀ op ∈ ((run n).wave g i).outstanding, ∀ warp < warps,
    (∀ byte, base + 4 * warp ≤ byte → byte < base + 4 * warp + 4 → Pipeline.Leaves Group waves op .lds byte) ∨
      i = site warp ∧ ∃ from', InCode program run g i base (·.arrive warps warp) from' n ∨ InCode program run g i base (·.leave warp) from' n
  /-- A warp that has ended, whose word is odd, does not begin the code again. -/
  last : ∀ n, ∀ warp < warps, InCode program run g (site warp) base (·.arrive warps warp) n n ∨
    InCode program run g (site warp) base (·.leave warp) n n → barWord run g base n warp % 2 = 0
  /-- A warp ends only behind the code for that, which stands directly before its `s_endpgm`. -/
  ends : ∀ n, ∀ warp < warps, ((run n).wave g (site warp)).status = .done → ∃ (c : WarpRegs) (pc stop size from' : Nat) (lane : Fin 64),
    c.At base ∧ PlacedAt program pc (c.leave warp) stop ∧ program stop = Option.some (.endpgm, size) ∧ from' ≤ n ∧
      Rests g (site warp) pc (run from') ∧ c.toWordRegs.Ready ((run from').wave g (site warp)).regs lane

/-- The warp arrives in step `t`. A warp that has arrived in the round before changes nothing. -/
def ArrivesIn (warps : Nat) (rounds : Nat → WarpRound) (warp t : Nat) : Prop :=
  rounds (t + 1) = (rounds t).arrive warps warp ∨ warp ∈ (rounds t).arrived ∧ rounds (t + 1) = rounds t

/-- `rounds` is the barrier of PTX at each step. It changes only by an arrival of a warp that is in the code of the arrival, and by the end of a
warp that is in the code for that.

A warp in `barrier.sync` arrives in one step, and it is in the code until it is past it, when the round in which it arrived has ended. In a
fair run it gets past it, if that round ends. A warp that ends is in a fair run past the code for that, and has then ended for the barrier. Each wave that has ended has ended for the barrier too. -/
def NumberedRunExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (run : Nat → Machine Group waves) (g : Group) (base warps : Nat) (site : Nat → Fin waves),
    NumberedRun program run g base warps site → ∃ rounds : Nat → WarpRound, rounds 0 = {} ∧
      (∀ n, rounds (n + 1) = rounds n ∨ ∃ warp < warps, warp ∉ (rounds n).ended ∧ ∃ from',
        (InCode program run g (site warp) base (·.arrive warps warp) from' n ∧ rounds (n + 1) = (rounds n).arrive warps warp) ∨
          (InCode program run g (site warp) base (·.leave warp) from' n ∧ rounds (n + 1) = (rounds n).exit warps warp)) ∧
      (∀ warp < warps, ∀ (c : WarpRegs) (from' pc top stop : Nat) (lane : Fin 64), c.At base →
        PlacedAt program pc (c.arrive warps warp) top → c.Waits program (List.range warps) top stop → Rests g (site warp) pc (run from') →
        c.toWordRegs.Ready ((run from').wave g (site warp)).regs lane →
        let past (n : Nat) : Prop := Rests g (site warp) stop (run n) ∧
          c.Kept ((run from').wave g (site warp)).regs ((run n).wave g (site warp)).regs ∧
          ∃ t, from' ≤ t ∧ t < n ∧ ArrivesIn warps rounds warp t ∧ (rounds t).number < (rounds n).number
        (∀ n, from' ≤ n → (∃ b ≤ n, past b) ∨ ((run n).wave g (site warp)).status = .running) ∧
        (Machine.Fair program run → (∀ t, from' ≤ t → ArrivesIn warps rounds warp t → ∃ later, (rounds t).number < (rounds later).number) →
          ∃ n, past n)) ∧
      (∀ warp < warps, ∀ (c : WarpRegs) (from' pc stop : Nat) (lane : Fin 64), c.At base → PlacedAt program pc (c.leave warp) stop →
        Rests g (site warp) pc (run from') → c.toWordRegs.Ready ((run from').wave g (site warp)).regs lane →
        let past (n : Nat) : Prop := Rests g (site warp) stop (run n) ∧ warp ∈ (rounds n).ended
        (∀ n, from' ≤ n → (∃ b ≤ n, past b) ∨ ((run n).wave g (site warp)).status = .running) ∧ (Machine.Fair program run → ∃ n, past n)) ∧
      ∀ n, ∀ warp < warps, ((run n).wave g (site warp)).status = .done → warp ∈ (rounds n).ended

/-- The premises hold of a run that ends. Here the one wave of a workgroup runs the code for the end of its warp and `s_endpgm`. The run is fair, and from
some step on it stays in a state in which the wave has ended and no step is possible. -/
def NumberedRunEndsExpected : Prop :=
  ∃ (program : Program) (run : Nat → Machine Unit 1) (site : Nat → Fin 1), NumberedRun program run () 0 1 site ∧ (run 0).Launched ∧ Machine.Fair program run ∧
    ∃ last, ∀ n, last ≤ n → run n = run last ∧ (run n).Finished ∧ ∀ m, ¬(run n).Step program m

end AMDGPU.Lowering.Rows
