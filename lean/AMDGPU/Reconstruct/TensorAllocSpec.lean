import AMDGPU.Lowering.Instr.ArriveRowSpec
import AMDGPU.Lowering.Instr.SwapLoopSpec

/-! Expected statements for `tcgen05.alloc`, `tcgen05.dealloc` and `tcgen05.relinquish_alloc_permit`, also with `.cta_group::2`.

The tensor memory of a CTA has 512 columns, which are allocated in powers of 2 from 32 up. The accumulators of AMD are registers, so the
allocator of PTX only hands out numbers here. Its state is one word of global memory for each pair of CTAs: bit `u` is set while the columns
from `32 * u` on are allocated in the CTA with the even rank, and bit `16 + u` for the other CTA. An allocation looks for the lowest free
columns and sets their bits with `cmpswap`, and tries again if the word has changed or nothing is free. `relinquish` takes no instruction: what
it forbids is undefined in PTX. -/

namespace AMDGPU.Lowering.Rows

variable {Group : Type} [DecidableEq Group] {waves : Nat}

/-! ### The allocator of PTX -/

/-- The live allocations of the two CTAs of a pair, each the first column and the number of columns, as `CTALocal.tmemLive`. -/
abbrev Live := Bool → List (Nat × Nat)

/-- A column count that `tcgen05.alloc` takes. -/
def ValidColumns (n : Nat) : Prop := n ∈ [32, 64, 128, 256, 512]

/-- The columns from `c` on are in no allocation of the list. -/
def FreeColumns (list : List (Nat × Nat)) (c n : Nat) : Prop := ∀ entry ∈ list, c + n ≤ entry.1 ∨ entry.1 + entry.2 ≤ c

/-- The lowest free columns at a multiple of `n`, in each CTA of `ranks`, as `freeRangeIn` finds them. -/
structure Lowest (live : Live) (ranks : List Bool) (n c : Nat) : Prop where
  aligned : n ∣ c
  inside : c + n ≤ 512
  free : ∀ rank ∈ ranks, FreeColumns (live rank) c n
  least : ∀ c' < c, n ∣ c' → ¬∀ rank ∈ ranks, FreeColumns (live rank) c' n

/-- `allocOp` on the live allocations. `relinquish` leaves them. -/
def Live.alloc (live : Live) (ranks : List Bool) (c n : Nat) : Live := fun rank => if rank ∈ ranks then live rank ++ [(c, n)] else live rank
def Live.dealloc (live : Live) (ranks : List Bool) (c n : Nat) : Live := fun rank => if rank ∈ ranks then (live rank).erase (c, n) else live rank

/-! ### The word -/

/-- The bit of the columns from `32 * u` on. -/
def unitBit (rank : Bool) (u : Nat) : Nat := if rank then 16 + u else u

/-- The word stands for the live allocations. -/
structure Columns (live : Live) (word : Word) : Prop where
  bits : ∀ rank, ∀ u < 16, word.getLsbD (unitBit rank u) = true ↔ ∃ entry ∈ live rank, entry.1 ≤ 32 * u ∧ 32 * u < entry.1 + entry.2
  valid : ∀ rank, ∀ entry ∈ live rank, ValidColumns entry.2 ∧ entry.2 ∣ entry.1 ∧ entry.1 + entry.2 ≤ 512
  apart : ∀ rank, (live rank).Pairwise fun a b => a.1 + a.2 ≤ b.1 ∨ b.1 + b.2 ≤ a.1

/-- The ranks that an operation is about: one CTA, or the pair. -/
def ranksOf : Option Bool → List Bool
  | some rank => [rank]
  | none => [false, true]

/-! ### The code -/

/-- VGPRs: `blank` holds 0, the word is at `addr`, and `seen`, `fresh` and `old` are temporaries. SGPRs: `n` holds the number of columns, `best`
gets the first column, and `w`, `m`, `low`, `t`, `u` are temporaries. -/
structure AllocRegs where
  blank : Nat
  addr : Nat
  seen : Nat
  fresh : Nat
  old : Nat
  n : Nat
  best : Nat
  w : Nat
  m : Nat
  low : Nat
  t : Nat
  u : Nat

namespace AllocRegs

variable (c : AllocRegs)

def vector : List Nat := [c.seen, c.fresh, c.old]
def scalar : List Nat := [c.best, c.w, c.m, c.low, c.t, c.u]

structure Apart : Prop where
  temporaries : c.vector.Nodup
  kept : ∀ register ∈ c.vector, register ≠ c.blank ∧ register ≠ c.addr ∧ register ≠ c.addr + 1
  scalars : (c.n :: c.scalar).Nodup
  below : ∀ register ∈ c.scalar, register < execReg

/-- `m` gets the bits of `n` columns from column 0 on, in one CTA or both, and `low` the number of their units less 1. -/
def shape (which : Option Bool) : List Instr :=
  [.sop2 .lshrB32 c.u (.reg c.n) (.lit 5), .sop2 .subU32 c.low (.reg c.u) (.lit 1), .sop2 .lshlB32 c.m (.lit 1) (.reg c.u),
    .sop2 .subU32 c.m (.reg c.m) (.lit 1)] ++
  match which with
  | some rank => [.sop2 .lshlB32 c.m (.reg c.m) (.lit (if rank then 16 else 0))]
  | none => [.sop2 .lshlB32 c.t (.reg c.m) (.lit 16), .sop2 .orB32 c.m (.reg c.m) (.reg c.t)]

/-- `best` gets `p` if the columns from `32 * p` on are aligned and free. -/
def try' (p : Nat) : List Instr :=
  let p : SSrc := .lit (BitVec.ofNat 32 p)
  [.sop2 .lshlB32 c.t (.reg c.m) p, .sop2 .andB32 c.t (.reg c.t) (.reg c.w), .sop2 .andB32 c.u (.reg c.low) p,
    .sop2 .orB32 c.t (.reg c.t) (.reg c.u), .scmpEqU32 (.reg c.t) (.lit 0), .scselect32 c.best p (.reg c.best)]

/-- The places from the last to the first, so that the lowest one stays. -/
def search : Nat → List Instr
  | 0 => []
  | p + 1 => c.try' p ++ search p

/-- The new word. If nothing is free, it is the old one. -/
def choose : List Instr :=
  [.sop2 .lshlB32 c.t (.reg c.m) (.reg c.best), .scmpEqU32 (.reg c.best) (.lit (-1)), .scselect32 c.t (.lit 0) (.reg c.t),
    .sop2 .orB32 c.t (.reg c.t) (.reg c.w), .vop1 .mov c.fresh (.scalar (.reg c.t)), .vop1 .mov c.seen (.scalar (.reg c.w))]

/-- `SCC` is set if the word had changed or nothing was free. -/
def check : List Instr :=
  [.readfirstlane c.t c.old, .sop2 .xorB32 c.t (.reg c.t) (.reg c.w), .scmpEqU32 (.reg c.best) (.lit (-1)), .scselect32 c.u (.lit 1) (.lit 0),
    .sop2 .orB32 c.t (.reg c.t) (.reg c.u), .scmp .lgU32 (.reg c.t) (.lit 0)]

/-- One try. -/
def turn (which : Option Bool) : List Instr :=
  [.atomic .add (some c.old) (.global c.addr 0) c.blank 0, waitAll] ++
    (([.readfirstlane c.w c.old] ++ c.shape which ++ [.smov c.best (.lit (-1))] ++ c.search 16 ++ c.choose) ++
      ([.atomic .cmpswap (some c.old) (.global c.addr 0) c.fresh c.seen, waitAll] ++ c.check))

/-- The loop, and the number of the first column. -/
def AllocAt (program : Program) (which : Option Bool) (top stop : Nat) : Prop :=
  ∃ exit, LoopAt program top (c.turn which) exit ∧ PlacedAt program exit [.sop2 .lshlB32 c.best (.reg c.best) (.lit 5)] stop

/-- Clear the bits of the `n` columns from the column in `best` on. -/
def free (which : Option Bool) : List Instr :=
  (c.shape which ++ [.sop2 .lshrB32 c.t (.reg c.best) (.lit 5), .sop2 .lshlB32 c.m (.reg c.m) (.reg c.t), .sop2 .xorB32 c.m (.reg c.m) (.lit (-1)),
    .vop1 .mov c.fresh (.scalar (.reg c.m))]) ++ [.atomic .and none (.global c.addr 0) c.fresh 0, waitAll]

/-- One lane acts for the warp, and `addr` has the place of the word. -/
structure Ready (r : Regs) (lane : Fin 64) (place n : Nat) : Prop where
  one : ∀ other : Fin 64, r.exec[other] = decide (other = lane)
  blank : (r.vgpr c.blank)[lane] = 0
  place : wordPlace .global r c.addr lane = place
  count : (r.sgpr c.n).toNat = n

end AllocRegs

/-- The word of a pair. -/
def columnWord (m : Machine Group waves) (place : Nat) : Word := m.global.read place

/-- The word with room for `n` columns in the CTAs of `which`. -/
def Roomy (which : Option Bool) (n : Nat) (word : Word) : Prop := ∀ live, Columns live word → ∃ c, Lowest live (ranksOf which) n c

/-- `tcgen05.alloc`. The word stands for the live allocations at any time, and only atomic
operations change it. The wave leaves the loop only after one step, from `before` to
`after`, in which the lowest columns that were free then became allocated, and `best` has the first of them. Nothing else in memory changes.
In a fair run it leaves the loop if from some step on the word stays and has room, as PTX needs free columns (`tcBlocked`). -/
def AllocExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (run : Nat → Machine Group waves) (c : AllocRegs) (which : Option Bool)
    (n place from' top stop : Nat) (lane : Fin 64), c.Apart → ValidColumns n → c.AllocAt program which top stop →
    (∀ k, (run k).Step program (run (k + 1))) → Rests g i top (run from') → c.Ready ((run from').wave g i).regs lane place n →
    Clean run from' .global place →
    let behind (k : Nat) : Prop := from' ≤ k ∧ Rests g i stop (run k) ∧
      Keeps ((run from').wave g i).regs ((run k).wave g i).regs c.vector c.scalar ∧
      ∃ before after, Takes program (run from') (run k) before after ∧ after.lds = before.lds ∧
        (∀ byte, byte < place ∨ place + 4 ≤ byte → after.global byte = before.global byte) ∧
        ∀ live, Columns live (columnWord before place) →
          let first := (((run k).wave g i).regs.sgpr c.best).toNat
          Lowest live (ranksOf which) n first ∧ Columns (live.alloc (ranksOf which) first n) (columnWord after place)
    (∀ k, from' ≤ k → (∃ before ≤ k, behind before) ∨ ((run k).wave g i).status = .running) ∧
    (Machine.Fair program run →
      (∃ reached, ∀ k, reached ≤ k → columnWord (run k) place = columnWord (run reached) place ∧ Roomy which n (columnWord (run k) place) ∧
        ∃ live, Columns live (columnWord (run k) place)) → ∃ k, behind k)

/-- `tcgen05.dealloc`, with the first column in `best`. In one step the allocation is no longer live. -/
def DeallocExpected (Group : Type) [DecidableEq Group] (waves : Nat) : Prop :=
  ∀ (program : Program) (g : Group) (i : Fin waves) (own : Space → Nat → Prop) (start : Machine Group waves) (c : AllocRegs)
    (which : Option Bool) (n place : Nat) (lane : Fin 64), c.Apart → ValidColumns n → c.Ready (start.wave g i).regs lane place n →
    AlwaysClean program start .global place →
    Performs program g i own (c.free which) start fun m => ∃ before after, Takes program start m before after ∧ after.lds = before.lds ∧
      (∀ byte, byte < place ∨ place + 4 ≤ byte → after.global byte = before.global byte) ∧
      ∀ live, Columns live (columnWord before place) →
        let first := ((start.wave g i).regs.sgpr c.best).toNat
        (∀ rank ∈ ranksOf which, (first, n) ∈ live rank) →
        Columns (live.dealloc (ranksOf which) first n) (columnWord after place)

/-- The word 0 is the allocator of two fresh CTAs, and whatever the word stands for, no column is in two live allocations. -/
def ColumnsExpected : Prop :=
  Columns (fun _ => []) 0 ∧ ∀ live word, Columns live word → ∀ rank column, ∀ a ∈ live rank, ∀ b ∈ live rank,
    a.1 ≤ column → column < a.1 + a.2 → b.1 ≤ column → column < b.1 + b.2 → a = b

end AMDGPU.Lowering.Rows
