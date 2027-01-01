import AMDGPU.Frontend.DecodeMode
import AMDGPU.Reconstruct.WalkSpec
import AMDGPU.Symbolic.Evaluate

/-! Decoded programs with loops over LDS buffers, and changed versions that are refused. The programs are inputs for testing
the verifier and correspond to no kernel. In the first the passes take three buffers in turn. The second has a loop in a loop.

In the first a workgroup has two waves of 64 lanes. In each pass every lane fills its word of one buffer and passes a barrier with the
store outstanding. It waits, and reads the word that the opposite lane wrote in the pass before. -/

namespace AMDGPU.Timeline.Turns

open Symbolic

/-- `v_lshl_add_u32 v1, v0, 2, s5`, `ds_write_b32 v1, v2`, `s_barrier`, `s_waitcnt lgkmcnt(0)`, `v_xor_b32 v3, 127, v0`,
`v_lshl_add_u32 v3, v3, 2, s6`, `ds_read_b32 v4, v3`, `s_waitcnt lgkmcnt(0)`, then `s5`, `s6` and `s7` move on by one place,
and the loop ends when `s4` reaches `s9`. `wait` stands for both waits, `read` is the second word of the address of the load,
and `move` is the instruction that sets the next `s5`. -/
def words (wait read move : Nat) : List Nat :=
  [0xd1fd0001, 0x00150500, 0xd81a0000, 0x00000201, 0xbf8a0000, wait, 0x2a0600ff, 0x0000007f, 0xd1fd0003, read,
   0xd86c0000, 0x04000003, wait, 0xbe880006, 0xbe860005, move, 0xbe870008, 0x81048104, 0xbf070904, 0xbf85ffec, 0xbf810000]

def good : List Nat := words 0xbf8cc07f 0x00190503 0xbe850007

def pass (words : List Nat) (again : Bool) : Option (SymPoint × List Event) :=
  match Decode.codeInMode .gfx950 .standard words with
  | .ok entries => (run (Code.ofEntries entries) [0] 100 [again] { regs := .launch [], pc := 0 }).toOption
  | .error _ => none

/-- At the head of the loop `s5` to `s7` hold the offsets of the buffer to fill, the one filled before and the next one. -/
def facts (turn : Fin 3) (wave : Fin 2) : Facts where
  registers := [(.sgpr 126, Lanes.full), (.sgpr 127, Lanes.full),
    (.vgpr 0, Lanes.ofWords fun lane => BitVec.ofNat 32 (64 * wave.val + lane.val)),
    (.sgpr 5, 512 * turn.val * Lanes.ones), (.sgpr 6, 512 * (turn + 2).val * Lanes.ones),
    (.sgpr 7, 512 * (turn + 1).val * Lanes.ones)]

/-- Runs 0 to 2 go back to the head with buffer `n`, and runs 3 to 5 leave the loop. -/
def turn (n : Fin 6) : Fin 3 := ⟨n.val % 3, Nat.mod_lt _ (by decide)⟩

def next (n : Fin 6) : List (Fin 6) := [[1, 4], [2, 5], [0, 3], [], [], []][n]

def stretch (back leave : SymPoint × List Event) (n : Fin 6) : Stretch 2 :=
  let run := if n.val < 3 then back else leave
  ⟨run.1, run.2, false, facts (turn n), ⟨0, 0⟩⟩

def accepted (words : List Nat) : Bool := match pass words true, pass words false with
  | some back, some leave => flows 1536 128 2 2 id (stretch back leave) next
  | _, _ => false

/-- The program passes. It is refused if nothing waits for the store and the load, if the load reads the buffer that is
being filled, and if the next pass fills the same buffer again. -/
def TurnsCheckedExpected : Prop :=
  Decode.codeInMode .gfx950 .standard good = Decode.codeInMode .gfx942 .standard good ∧ accepted good = true ∧
  accepted (words 0xbf800000 0x00190503 0xbe850007) = false ∧ accepted (words 0xbf8cc07f 0x00150503 0xbe850007) = false ∧
  accepted (words 0xbf8cc07f 0x00190503 0xbe850005) = false

/-- The runs of `count + 1` passes. -/
def path (count : Nat) : List (Fin 6) :=
  (List.range count).map (fun pass => ⟨pass % 3, by omega⟩) ++ [⟨count % 3 + 3, by omega⟩]

structure Start (env : Fin 2 → Env) : Prop where
  start : ∀ wave, (env wave).start = 0
  full : ∀ wave, (env wave).regs.sgpr 126 = 0xffffffff ∧ (env wave).regs.sgpr 127 = 0xffffffff
  items : ∀ wave, ∀ lane : Fin 64, ((env wave).regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * wave.val + lane.val)
  buffers : ∀ wave, (env wave).regs.sgpr 5 = 0 ∧ (env wave).regs.sgpr 6 = 1024 ∧ (env wave).regs.sgpr 7 = 512

/-- For any number of passes, no two operations meet in an interval in which both are outstanding, in one wave or in two, and
all accesses are aligned and inside the three buffers. -/
def TurnsExpected : Prop := ∀ back leave, pass good true = some back → pass good false = some leave →
  ∀ (env : Fin 2 → Env) (count : Nat), Start env →
  let node (n : Fin 6) : Node 2 := (stretch back leave n, fun wave => ((stretch back leave n).found 1536 id wave).getD [])
  let live := fun wave => liveOn node (path count) (env wave)
  (∀ wave, ∀ entry ∈ issuedOn node (path count) (env wave), entry ∈ live wave) ∧
  (∀ i j, i ≠ j → ∀ a ∈ live i, ∀ b ∈ live j, a.1 = b.1 → ¬Meet a.2 b.2) ∧
  (∀ i, (live i).Pairwise fun a b => a.1 = b.1 → ¬Meet a.2 b.2) ∧
  ∀ i, ∀ entry ∈ live i, (∀ read ∈ entry.2.reads, read.1 = .lds → read.2 % entry.2.size = 0 ∧ read.2 + entry.2.size ≤ 1536) ∧
    ∀ store ∈ entry.2.stores .lds, store.1 % entry.2.size = 0 ∧ store.1 + entry.2.size ≤ 1536

end AMDGPU.Timeline.Turns

/-! ### A loop in a loop -/

namespace AMDGPU.Timeline.Inner

open Symbolic

/-- `v_lshlrev_b32 v1, 2, v0`, `ds_write_b32 v1, v2`, `s_waitcnt lgkmcnt(0)`, `s_barrier`, `s_mov_b32 s5, 0`, then the inner
loop: `v_xor_b32 v3, 127, v0`, `v_lshlrev_b32 v3, 2, v3`, `ds_read_b32 v4, v3`, `s_waitcnt lgkmcnt(0)`, `v_xor_b32 v2, v2, v4`,
`s_nop`, and a branch back until `s5` is `s6`. The outer loop ends with `s_barrier` and a branch back until `s4` is `s9`.
`first`, `within` and `last` stand at the places of the two barriers and of the `s_nop`. -/
def words (first within last : Nat) : List Nat :=
  [0x24020082, 0xd81a0000, 0x00000201, 0xbf8cc07f, first, 0xbe850080, 0x2a0600ff, 0x0000007f, 0x24060682, 0xd86c0000,
   0x04000003, 0xbf8cc07f, 0x2a040902, within, 0x81058105, 0xbf070605, 0xbf85fff5, last, 0x81048104, 0xbf070904, 0xbf85ffeb,
   0xbf810000]

def good : List Nat := words 0xbf8a0000 0xbf800000 0xbf8a0000

/-- The head of the outer loop is at 0 and the one of the inner loop at 6. -/
def part (words : List Nat) (pc : Nat) (decisions : List Bool) : Option (SymPoint × List Event) :=
  match Decode.codeInMode .gfx950 .standard words with
  | .ok entries => (run (Code.ofEntries entries) [0, 6] 100 decisions { regs := .launch [], pc }).toOption
  | .error _ => none

/-- From the outer to the inner head, once around the inner loop, from the inner to the outer head, and to the end. -/
def parts (words : List Nat) : Option (List (SymPoint × List Event)) :=
  [part words 0 [], part words 6 [true], part words 6 [false, true], part words 6 [false, false]].mapM id

def facts (wave : Fin 2) : Facts where
  registers := [(.sgpr 126, Lanes.full), (.sgpr 127, Lanes.full),
    (.vgpr 0, Lanes.ofWords fun lane => BitVec.ofNat 32 (64 * wave.val + lane.val))]

def next (n : Fin 4) : List (Fin 4) := [[1, 2, 3], [1, 2, 3], [0], []][n]

def stretch (runs : Fin 4 → SymPoint × List Event) (n : Fin 4) : Stretch 2 := ⟨(runs n).1, (runs n).2, false, facts, ⟨0, 0⟩⟩

def accepted (words : List Nat) : Bool := match parts words with
  | some [a, b, c, d] => flows 512 128 1 3 id (stretch fun n => [a, b, c, d][n]) next
  | _ => false

/-- The program passes, also if the inner loop has a barrier. It is refused without the barrier after the stores, and without
a barrier between the last loads and the stores of the next outer pass. -/
def InnerCheckedExpected : Prop :=
  Decode.codeInMode .gfx950 .standard good = Decode.codeInMode .gfx942 .standard good ∧ accepted good = true ∧
  accepted (words 0xbf8a0000 0xbf8a0000 0xbf8a0000) = true ∧
  accepted (words 0xbf800000 0xbf800000 0xbf8a0000) = false ∧ accepted (words 0xbf8a0000 0xbf800000 0xbf800000) = false

structure Start (env : Fin 2 → Env) : Prop where
  start : ∀ wave, (env wave).start = 0
  full : ∀ wave, (env wave).regs.sgpr 126 = 0xffffffff ∧ (env wave).regs.sgpr 127 = 0xffffffff
  items : ∀ wave, ∀ lane : Fin 64, ((env wave).regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * wave.val + lane.val)

/-- For any number of outer passes, and any number of inner passes in each of them, no two operations meet in an interval, in
one wave or in two, and all accesses are aligned and inside the buffer. -/
def InnerExpected : Prop := ∀ a b c d, parts good = some [a, b, c, d] →
  ∀ (env : Fin 2 → Env) (path : List (Fin 4)), Start env → Path next (0 :: path) →
  let stretch := stretch fun n => [a, b, c, d][n]
  let node (n : Fin 4) : Node 2 := (stretch n, fun wave => ((stretch n).found 512 id wave).getD [])
  let live := fun wave => liveOn node (0 :: path) (env wave)
  (∀ wave, ∀ entry ∈ issuedOn node (0 :: path) (env wave), entry ∈ live wave) ∧
  (∀ i j, i ≠ j → ∀ a ∈ live i, ∀ b ∈ live j, a.1 = b.1 → ¬Meet a.2 b.2) ∧
  (∀ i, (live i).Pairwise fun a b => a.1 = b.1 → ¬Meet a.2 b.2) ∧
  ∀ i, ∀ entry ∈ live i, (∀ read ∈ entry.2.reads, read.1 = .lds → read.2 % entry.2.size = 0 ∧ read.2 + entry.2.size ≤ 512) ∧
    ∀ store ∈ entry.2.stores .lds, store.1 % entry.2.size = 0 ∧ store.1 + entry.2.size ≤ 512

end AMDGPU.Timeline.Inner
