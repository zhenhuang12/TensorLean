import AMDGPU.Reconstruct.PipelineWorkSpec
import AMDGPU.Reconstruct.StreamsSpec

/-! Expected statements for work that copies tiles, and for pipelines whose waves copy tiles through ring buffers.

A tile is 64 words, one for each lane. A producer copies tiles from global memory to a slot in LDS before it says that the slot is
full. A consumer copies them from the slot to global memory of its own after it has waited, and then frees the slot. All 64 lanes
work, and one lane stands for the wave in the synchronization. -/

namespace AMDGPU.Pipeline

open Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat} {ι : Type}

/-- A tile goes from one place to the other. -/
structure Copy where
  source : Space
  first : Nat
  target : Space
  last : Nat

/-- `v10` has the address in LDS, or `v10` and `v11` the one in global memory. -/
def tileAddress : Space → Address
  | .lds => .lds 10 0
  | .global => .global 10 0

namespace Copy

/-- `v8` is the offset of the lane, `v12` the word. -/
def code (c : Copy) : List (Instr × Nat) :=
  let aim (place : Nat) : List (Instr × Nat) :=
    [(.vop2 .addU32 10 (.scalar (.lit (BitVec.ofNat 32 place))) (.vgpr 8), 2),
      (.vop1 .mov 11 (.scalar (.lit (BitVec.ofNat 32 (place / 2 ^ 32)))), 2)]
  [(.smov64 execReg (.lit (-1)), 1), (.mbcnt false 8 (.scalar (.lit (-1))) (.scalar (.lit 0)), 2),
    (.mbcnt true 8 (.scalar (.lit (-1))) (.vgpr 8), 2), (.vop2 .lshlrev 8 (.scalar (.lit 2)) (.vgpr 8), 1)] ++
  aim c.first ++ [(.load 1 12 (tileAddress c.source), 2), (waitAll, 1)] ++
  aim c.last ++ [(.store 1 12 (tileAddress c.target), 2), (waitAll, 1), (.smov64 execReg (.lit 1), 1)]

/-- The tile lies within 4 GiB, and in LDS within the addresses that the instructions reach. -/
def Reached (space : Space) (place : Nat) : Prop :=
  place % 2 ^ 32 + 256 ≤ 2 ^ 32 ∧ place < if space = .lds then 2 ^ 32 else 2 ^ 64

def Fits (c : Copy) : Prop := Reached c.source c.first ∧ Reached c.target c.last

def uses (c : Copy) (space : Space) (byte : Nat) (use : Use) : Prop :=
  use = .read ∧ space = c.source ∧ c.first ≤ byte ∧ byte < c.first + 256 ∨
    use = .write ∧ space = c.target ∧ c.last ≤ byte ∧ byte < c.last + 256

/-- The target has no counter that workgroup `g` can reach. -/
def Clear (c : Copy) (C : Counters Group) (g : Group) : Prop :=
  ∀ o < C.number, (∀ h, C.home o = some h → h = g) → c.target = (if (C.home o).isSome then .lds else .global) →
    C.place o + 4 ≤ c.last ∨ c.last + 256 ≤ C.place o

end Copy

/-- The code of copies, one after the other. -/
def copies (list : List Copy) : List (Instr × Nat) := list.flatMap Copy.code

def copiesUse (list : List Copy) (space : Space) (byte : Nat) (use : Use) : Prop := ∃ c ∈ list, c.uses space byte use

/-- Copies are work. -/
def CopiesExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (C : Counters Group) (g : Group) (list : List Copy),
    (∀ c ∈ list, c.Fits ∧ c.Clear C g) → ∃ inside, Serial waves C g (copies list) (copiesUse list) inside

/-- Once the wave stands before the last instruction of the copy, the target has had the 64 words that the lanes loaded. Each byte
loaded is one that the memory could return at some time during the copy. -/
def CopiedExpected : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat) (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop)
    (start : Machine Group waves) (c : Copy), c.Fits → (∀ byte, c.last ≤ byte → byte < c.last + 256 → own c.target byte) →
    Performs program g i own (c.code.map Prod.fst) start fun m => ∀ lane < 64, ∀ k < 4, ∃ seen : Machine Group waves,
      start.Reachable program seen ∧ seen.Reachable program m ∧
        seen.Visible g .vector c.source (c.first + 4 * lane + k) (m.memory g c.target (c.last + 4 * lane + k))

/-! ### Rings that hold tiles -/

/-- Where the tiles are. Each producer of a ring has a tile of its own in every slot, and each consumer one in global memory for
every tile that it takes. -/
structure Tiles (ι : Type) where
  slot : Nat → Nat → ι → Nat
  source : Nat → Nat → ι → Nat
  sink : ι → Nat → Nat → ι → Nat

def Blocks (a b : Nat) : Prop := a + 256 ≤ b ∨ b + 256 ≤ a

namespace Tiles

variable [Fintype ι] (T : Tiles ι) (S : Streams ι)

/-- What a producer does before it says that the slot is full. -/
def give (i : ι) : Option Job → List Copy
  | some (.fill r n) => [⟨.global, T.source r n i, .lds, T.slot r (n % S.slots r) i⟩]
  | _ => []

/-- What a consumer does when it finds the slot full. -/
noncomputable def get (j : ι) : Option Job → List Copy
  | some (.take r n) => (Finset.univ.filter fun p => S.producer p r = true).toList.map fun p =>
      ⟨.lds, T.slot r (n % S.slots r) p, .global, T.sink j r n p⟩
  | _ => []

/-- The copies of wave `i` between its actions `k - 1` and `k`. -/
noncomputable def list (i : ι) (k : Nat) : List Copy :=
  (if k = 0 then [] else T.get S i (S.program.jobs i)[k - 1]?) ++ T.give S i (S.program.jobs i)[k]?

/-- The tiles in use do not overlap each other or the counters. -/
structure Apart (C : Counters Group) : Prop where
  slots : ∀ r < S.rings, ∀ s < S.slots r, ∀ p, ∀ r' < S.rings, ∀ s' < S.slots r', ∀ p', (r, s, p) ≠ (r', s', p') →
    Blocks (T.slot r s p) (T.slot r' s' p')
  sinks : ∀ j, ∀ r < S.rings, ∀ n < S.total r, ∀ p j', ∀ r' < S.rings, ∀ n' < S.total r', ∀ p', j ≠ j' → Blocks (T.sink j r n p) (T.sink j' r' n' p')
  sources : ∀ r < S.rings, ∀ n < S.total r, ∀ p j, ∀ r' < S.rings, ∀ n' < S.total r', ∀ p', Blocks (T.source r n p) (T.sink j r' n' p')
  counters : ∀ o < C.number, ∀ r < S.rings,
    (if (C.home o).isSome then ∀ s < S.slots r, ∀ p, C.place o + 4 ≤ T.slot r s p ∨ T.slot r s p + 256 ≤ C.place o
      else ∀ n < S.total r, ∀ p, (C.place o + 4 ≤ T.source r n p ∨ T.source r n p + 256 ≤ C.place o) ∧
        ∀ j, C.place o + 4 ≤ T.sink j r n p ∨ T.sink j r n p + 256 ≤ C.place o)
  reached : ∀ r < S.rings, (∀ s < S.slots r, ∀ p, Copy.Reached .lds (T.slot r s p)) ∧
    ∀ n < S.total r, ∀ p, Copy.Reached .global (T.source r n p) ∧ ∀ j, Copy.Reached .global (T.sink j r n p)

end Tiles

/-- The waves of one workgroup pass tiles through any such rings, with all 64 lanes. In every execution, whatever the order of
steps and completions:
* some step is possible until all waves have ended, and every fair execution comes to that end,
* no two waves ever have conflicting operations outstanding,
* from the step at which a producer says that its slot is full until the consumer has read it, the tile is what the producer
left, and no load can return anything else,
* the dispatch leaves the last value of each byte of global memory, in whatever order the caches are written back. The tiles stay in
one workgroup, so this needs no write-back in the code. -/
def TilesPass {ι : Type} [Fintype ι] [DecidableEq ι] (S : Streams ι) : Prop :=
  ∀ (Group : Type) [DecidableEq Group] (waves : Nat)
    (site : ι → Group × Fin waves) (C : Counters Group) (T : Tiles ι), C.Fits → Function.Bijective site →
    (∀ i j, (site i).1 = (site j).1) →
    (∀ i, ∀ a ∈ S.program.model.prog i, a.counter < C.number ∧ ∀ h, C.home a.counter = some h → h = (site i).1) →
    (∀ o phase, C.expected o = S.program.model.need o phase) → T.Apart S C →
    ∀ (program : Program) (start : Machine Group waves),
      WorkReady program C site (fun i k => copies (T.list S i k)) S.program.model.prog start → Quiet program C site start →
      (∀ m, start.Reachable program m → (∀ m', ¬m.Step program m') → m.Finished) ∧
      (∀ run, Execution program start run → Machine.Fair program run → ∃ n, ∀ k, n ≤ k → (run k).Finished) ∧
      (∀ m, start.Reachable program m → ¬m.Race) ∧
      (∀ m, start.Reachable program m → ∀ byte, start.Settled byte → ∀ memory, m.Leaves memory → memory byte = m.global byte) ∧
      ∀ run, Execution program start run → ∃ follow : Nat → State ι, S.program.model.Run follow ∧
        ∀ p c r n a b byte, (S.program.jobs p)[a]? = some (.fill r n) → (S.program.jobs c)[b]? = some (.take r n) →
          T.slot r (n % S.slots r) p ≤ byte → byte < T.slot r (n % S.slots r) p + 256 →
          (∀ k, b < (follow k).pos c → a < (follow k).pos p) ∧
          ∀ k later, a < (follow k).pos p → k ≤ later → (follow later).pos c ≤ b + 1 →
            (run later).lds (site c).1 byte = (run k).lds (site c).1 byte ∧
              ∀ cache value, (run later).Visible (site c).1 cache .lds byte value ↔ value = (run k).lds (site c).1 byte

def TilesPassExpected : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Streams ι), S.Valid → TilesPass S

/-- Tiles one after the other, with room for `K` slots and `M` items in each ring. -/
noncomputable def packed (S : Streams ι) [Fintype ι] (K M low high : Nat) : Tiles ι :=
  let W := Fintype.card ι
  let number (i : ι) : Nat := Fintype.equivFin ι i
  let all := S.rings * M * W
  { slot := fun r s p => low + 256 * ((r * K + s) * W + number p)
    source := fun r n p => high + 256 * ((r * M + n) * W + number p)
    sink := fun j r n p => high + 256 * (all + ((r * M + n) * W + number p) * W + number j) }

/-- They fit for every loop, if the sizes stay below those of the address spaces. -/
def PackedExpected : Prop :=
  ∀ (ι : Type) [Fintype ι] (S : Streams ι) (Group : Type) (C : Counters Group) (K M low high : Nat),
    (∀ r < S.rings, S.slots r ≤ K ∧ S.total r ≤ M) → 256 ∣ low → 256 ∣ high →
    (∀ o < C.number, C.place o + 4 ≤ if (C.home o).isSome then low else high) →
    low + 256 * (S.rings * K * Fintype.card ι) ≤ 2 ^ 32 →
    high + 256 * (S.rings * M * Fintype.card ι * (1 + Fintype.card ι)) ≤ 2 ^ 64 → (packed S K M low high).Apart S C

/-- So programs for the pipelines of `KernelsExpected` exist for all numbers of waves, tiles, blocks, groups and tasks that fit in memory, with
such data, from a launch that meets the conditions of `TilesPassExpected`. Some fair execution of it exists. -/
def TilesRun {ι : Type} [Fintype ι] [DecidableEq ι] (S : Streams ι) : Prop :=
  ∀ (waves : Nat) (site : ι ≃ Unit × Fin waves) (T : Tiles ι),
    Fintype.card ι < 2 ^ 31 → ∃ (C : Counters Unit) (program : Program) (start : Machine Unit waves),
      (∀ o, C.home o = some ()) ∧ (∀ o, C.place o = 4 * o) ∧ (4 * C.number ≤ 2 ^ 32 → C.Fits) ∧
      (∀ i, ∀ a ∈ S.program.model.prog i, a.counter < C.number) ∧ (∀ o phase, C.expected o = S.program.model.need o phase) ∧
      WorkReady program C site (fun i k => copies (T.list S i k)) S.program.model.prog start ∧ Quiet program C site start ∧
      start.Launched ∧ ∃ run, Execution program start run ∧ Machine.Fair program run

def TilesRunExpected : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (S : Streams ι), TilesRun S

end AMDGPU.Pipeline
