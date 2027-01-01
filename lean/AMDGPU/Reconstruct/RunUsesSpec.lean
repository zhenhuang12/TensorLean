import AMDGPU.Reconstruct.BarrierPlanSpec
import AMDGPU.Reconstruct.FootprintCertSpec

/-! Expected statements for the LDS accesses of one symbolic run, for programs that are composed from several runs.
The registers that decide the addresses are known at the start of a run. If a loop body leaves them as they are,
the same list describes every pass. -/

namespace AMDGPU.Timeline

open Symbolic Footprint

variable {waves : Nat}

/-- The accesses of one operation: the bytes that it reads and the ones that it writes. Each is aligned and inside
`limit` bytes, and no two lanes write one byte. -/
def part (limit : Nat) (wave : Fin waves) (interval : Nat) (touched : Touched) : Option (List (Use waves)) :=
  match mark limit true 0 touched.reads 0, mark limit false 0 touched.writes 0 with
  | some reads, some writes => some [⟨wave, interval, interval, false, reads, fun _ => 0⟩,
      ⟨wave, interval, interval, true, writes, fun _ => 0⟩]
  | _, _ => none

/-- The accesses of a run, one list for each operation. Accesses that cross a barrier are not supported. -/
def parts (log : Log (Option Nat)) (limit : Nat) (wave : Fin waves) : List Event → Option (List (List (Use waves)))
  | [] => some []
  | .access interval op :: rest => do
    let first ← (touched? log op).bind (part limit wave interval)
    return first :: (← parts log limit wave rest)
  | .readback _ op _ :: rest | .update _ op :: rest =>
    bif op.isGlobal then (parts log limit wave rest).map ([] :: ·) else none
  | .unwaited .. :: _ => none
  | _ :: rest => parts log limit wave rest

/-- The accesses of LDS are aligned and inside `limit` bytes, and lanes that store to one byte store the same
there. -/
structure Tidy (limit : Nat) (op : Pending) : Prop where
  reads : ∀ read ∈ op.reads, read.1 = .lds → read.2 % op.size = 0 ∧ read.2 + op.size ≤ limit
  stores : ∀ store ∈ op.stores .lds, store.1 % op.size = 0 ∧ store.1 + op.size ≤ limit
  single : ∀ a ∈ entriesOf op .lds, ∀ b ∈ entriesOf op .lds, ∀ byte, At a byte → At b byte →
    byteOf a byte = byteOf b byte

/-- The list describes the operations of the run, when the run starts with the known registers in interval
`env.start`. Every address is aligned and inside LDS. -/
def PartsExpected : Prop := ∀ (waves : Nat) (G : Graph) (known : Known) (env : Env) (limit : Nat) (wave : Fin waves)
    (events : List Event) (lists : List (List (Use waves))), G.Wf → Bounded G events → known.Holds env →
  parts (values G known) limit wave events = some lists →
    List.Forall₂ Matches (operations env G events) (lists.map (·.map (·.shift env.start))) ∧
    (∀ list ∈ lists, ∀ use ∈ list, use.wave = wave) ∧
    ∀ entry ∈ operations env G events, Tidy limit entry.2

/-- The values of some registers after a run. -/
def after (last : SymPoint) (log : Log (Option Nat)) (known : Known) (registers : List Op) : Option Known :=
  all? (registers.map fun register => (match register with
    | .sgpr index => (match last.regs.sgpr.get index with
      | some id => (value? log id).map fun packed => Lanes.lane packed 0 * Lanes.ones
      | none => known.get register)
    | .vgpr index => match last.regs.vgpr.get index with
      | some id => value? log id
      | none => known.get register
    | _ => none).map fun packed => (register, packed))

/-- The known registers hold their computed values where the next run starts. -/
def AfterExpected : Prop := ∀ (last : SymPoint) (env : Env) (known next : Known) (registers : List Op),
  last.regs.graph.Wf → (∀ index id, last.regs.sgpr.get index = some id ∨ last.regs.vgpr.get index = some id →
    id < last.regs.graph.size) → known.Holds env →
  after last (values last.regs.graph known) known registers = some next → next.Holds (last.after env)

/-- A loop body that keeps the known registers keeps them for any number of passes. -/
def IterateExpected : Prop := ∀ (last : SymPoint) (env : Env) (known : Known) (registers : List Op),
  last.regs.graph.Wf → (∀ index id, last.regs.sgpr.get index = some id ∨ last.regs.vgpr.get index = some id →
    id < last.regs.graph.size) → known.Holds env →
  after last (values last.regs.graph known) known registers = some known →
    ∀ passes, known.Holds (last.iterate env passes) ∧
      (last.iterate env passes).start = env.start + passes * last.interval

end AMDGPU.Timeline
