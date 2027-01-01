import AMDGPU.Frontend.DecodeMode
import AMDGPU.Reconstruct.LoopedGlobalSpec
import AMDGPU.Symbolic.Evaluate

/-! A decoded program with a loop whose global stores pass the check, and changed versions that do not. The programs are
inputs for testing the verifier and correspond to no kernel. Each workgroup has two waves of 64 lanes and stores 128
words in every row of a buffer, one row in each pass. The stride, the number of rows, the pointer and the number of
workgroups are arbitrary. -/

namespace AMDGPU.Timeline.Rows

open Symbolic Separation

/-- Every lane stores `v2` in its word of LDS and, after a barrier, loads the word of the opposite lane into `v5`:
`v_lshlrev_b32 v3, 2, v0`, `ds_write_b32 v3, v2`, `s_waitcnt lgkmcnt(0)`, `s_barrier`, `v_xor_b32 v4, 127, v0`,
`v_lshlrev_b32 v4, 2, v4`, `ds_read_b32 v5, v4`, `s_waitcnt lgkmcnt(0)`, `s_barrier`. Then it stores `v5` in the row:
`s_mul_i32 s5, s4, s6`, `v_lshl_add_u32 v1, s8, 7, v0`, `v_lshl_add_u32 v1, v1, 2, s5`,
`buffer_store_dword v5, v1, s[0:3], 0 offen`, `s_add_i32 s4, s4, 1`, `s_cmp_lg_u32 s4, s7`, `s_cbranch_scc1`,
`s_endpgm`. `group` and `offset` are the second words of the additions, and `filled` and `read` stand at the places of the
two barriers. -/
def words (group offset : Nat) (filled : Nat := 0xbf8a0000) (read : Nat := 0xbf8a0000) : List Nat :=
  [0x24060082, 0xd81a0000, 0x00000203, 0xbf8cc07f, filled, 0x2a0800ff, 0x0000007f, 0x24080882, 0xd86c0000, 0x05000004,
   0xbf8cc07f, read, 0x92050604, 0xd1fd0001, group, 0xd1fd0001, offset, 0xe0701000, 0x80000501, 0x81048104, 0xbf070704,
   0xbf85ffea, 0xbf810000]

def good : List Nat := words 0x04010e08 0x00150501

/-- A run from the head of the loop with full `EXEC`, where the store of the pass before may be outstanding. It ends at the
head or at the end of the program. -/
def pass (words : List Nat) (again : Bool) : Option (SymPoint × List Event) :=
  match Decode.codeInMode .gfx950 .standard words with
  | .ok entries => (run (Code.ofEntries entries) [0] 100 [again]
      { regs := .launch [(126, 0xffffffff), (127, 0xffffffff)], pc := 0, olderVm := true }).toOption
  | .error _ => none

/-- The buffer: words, each of `width` lanes for a workgroup, and rows. -/
def tensors (width : Nat) (pointer : Id × Id) : List Tensor :=
  [{ pointers := [pointer], size := 4
     dims := [⟨⟨4, []⟩, width, some 8⟩, ⟨⟨0, [(6, 1)]⟩, 1, some 4⟩] }]

def place (i : Fin 2) (_ : Nat) (lane : Fin 64) : Nat × List Nat := (0, [64 * i.val + lane.val, 0])

def sites (width : Nat) (pointer : Id × Id) (place : Fin 2 → Nat → Fin 64 → Nat × List Nat) (last : SymPoint) : Sites 2 where
  uniforms i := launchUniform last.regs.graph (64 * i.val)
  forms i := last.regs.graph.wides (launchUniform last.regs.graph (64 * i.val))
  fuel := 14
  tensors := tensors width pointer
  place := place

def passes (words : List Nat) (width : Nat) (pointer : Id × Id) (place : Fin 2 → Nat → Fin 64 → Nat × List Nat) :
    Bool :=
  [true, false].all fun again => match pass words again with
    | some (last, events) =>
      let sites := sites width pointer place last
      Separation.check last.regs.graph sites.uniforms sites.forms sites.fuel sites.tensors events sites.place
    | none => false

/-- The program passes the check, and both targets decode it alike. The check fails if a workgroup is said to have 64
lanes, if both waves are said to store the same words, if the row is not part of the offset (`s9` in place of `s5`), and
if a workgroup moves by 64 words only. -/
def RowsCheckedExpected : Prop :=
  Decode.codeInMode .gfx950 .standard good = Decode.codeInMode .gfx942 .standard good ∧
  passes good 128 (21, 26) place = true ∧
  passes good 64 (21, 26) place = false ∧
  passes good 128 (21, 26) (fun _ _ lane => (0, [lane.val, 0])) = false ∧
  passes (words 0x04010e08 0x00250501) 128 (22, 27) place = false ∧
  passes (words 0x04010c08 0x00150501) 128 (21, 26) place = false

/-- How the waves of a workgroup arrive at the loop. -/
structure Start {groups : Nat} (env : Fin groups → Fin 2 → Env) (base stride rows : Nat) : Prop where
  items : ∀ g i, ∀ lane : Fin 64, ((env g i).regs.vgpr 0)[lane] = BitVec.ofNat 32 (64 * i.val + lane.val)
  /-- All waves of a workgroup have the same scalar registers. -/
  shared : ∀ g i j, ∀ index < 128, (env g i).regs.sgpr index = (env g j).regs.sgpr index
  memory : ∀ g i j, (env g i).global = (env g j).global
  pointer : ∀ g i, (pair ((env g i).regs.sgpr 0) ((env g i).regs.sgpr 1 &&& 0xffff)).toNat = base
  first : ∀ g i, (env g i).regs.sgpr 4 = 0
  stride : ∀ g i, (env g i).regs.sgpr 6 = BitVec.ofNat 32 stride
  rows : ∀ g i, (env g i).regs.sgpr 7 = BitVec.ofNat 32 rows
  group : ∀ g i, (env g i).regs.sgpr 8 = BitVec.ofNat 32 g.val

/-- For any number of rows, stride, pointer and number of workgroups, the program passes through the loop `rows - 1`
times and leaves it once, and no byte has two writers or two values. All stores are inside the buffer. -/
def RowsExpected : Prop := ∀ again exit, pass good true = some again → pass good false = some exit →
  ∀ (groups : Nat) (env : Fin groups → Fin 2 → Env) (base stride rows : Nat), Start env base stride rows → 0 < rows →
    512 * groups ≤ stride → rows * stride < 2 ^ 32 →
  let program : List (Stretch 2) := [⟨again.1, again.2, true, fun _ => ⟨[], []⟩, ⟨0, 0⟩⟩,
    ⟨exit.1, exit.2, false, fun _ => ⟨[], []⟩, ⟨0, 0⟩⟩]
  let stored := gridStores (fun _ _ => True) (fun _ : Fin groups => program) (fun _ _ => [rows - 1, 1]) env
  (∀ g i, trips (env g i) 4 7 = rows - 1) ∧ OneWriter stored ∧
  ∀ w, ∀ entry ∈ stored w, base ≤ entry.address ∧ entry.address + entry.size ≤ base + rows * stride

end AMDGPU.Timeline.Rows
