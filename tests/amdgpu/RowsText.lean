import AMDGPU.Lowering.Instr.AsyncCopySpec
import AMDGPU.Lowering.Instr.BulkSpec
import AMDGPU.Lowering.Instr.CopyGroupsSpec
import AMDGPU.Lowering.Instr.GuardLoopSpec
import AMDGPU.Lowering.Instr.PollSpec
import AMDGPU.Lowering.Instr.SitesSpec

/-! Print the sequences of the PTX instruction rows as assembly text for `isa_rows.py`. Each line has a name and
the instructions of a sequence. The sequences are the terms that the theorems are about, so the device runs what
the proofs describe. An instruction that this file cannot print is an error. -/

open AMDGPU Lowering.Rows

def literal (value : Word) : String :=
  if value.toNat ≤ 64 then toString value.toNat
  else if (-16 : Int) ≤ value.toInt ∧ value.toInt < 0 then toString value.toInt
  else s!"0x{String.ofList (Nat.toDigits 16 value.toNat)}"

def scalar (index : Nat) : String :=
  if index = execReg then "exec_lo" else if index = execReg + 1 then "exec_hi" else s!"s{index}"

def pair (low : Nat) : String := if low = execReg then "exec" else s!"s[{low}:{low + 1}]"

def ssrc : SSrc → String
  | .reg index => scalar index
  | .lit value => literal value

def ssrc64 : SSrc64 → Option String
  | .reg low => some (pair low)
  | .lit _ => none

def vsrc : VSrc → String
  | .vgpr index => s!"v{index}"
  | .scalar source => ssrc source

def vectorOp1 : VOp1 → Option String
  | .mov => "v_mov_b32"
  | .bfrev => "v_bfrev_b32"
  | .not => "v_not_b32"
  | .ffbhU32 => "v_ffbh_u32"
  | .ffbhI32 => "v_ffbh_i32"

def vectorOp2 : VOp2 → Option String
  | .and => "v_and_b32"
  | .or => "v_or_b32"
  | .xor => "v_xor_b32"
  | .lshlrev => "v_lshlrev_b32"
  | .lshrrev => "v_lshrrev_b32"
  | .addU32 => "v_add_u32"
  | .subU32 => "v_sub_u32"
  | .minI32 => "v_min_i32"
  | .maxI32 => "v_max_i32"
  | .minU32 => "v_min_u32"
  | .maxU32 => "v_max_u32"
  | _ => none

def comparison : Lowering.Ops.Compare → String
  | .lt => "lt" | .eq => "eq" | .le => "le" | .gt => "gt" | .ne => "ne" | .ge => "ge"

def vectorAddress : Address → Option (String × String × String)
  | .lds addr offset => some ("ds", s!"v{addr}", s!" offset:{offset}")
  | .global addr offset => some ("global", s!"v[{addr}:{addr + 1}]", s!", off offset:{offset}")
  | _ => none

/-- `label` is the target of a branch. -/
def text (label : String) : Instr → Option String
  | .nop states => some s!"s_nop {states - 1}"
  | .barrier => some "s_barrier"
  | .waitcnt vm lgkm =>
    let vector := (vm.map fun count => [s!"vmcnt({count})"]).getD []
    some ("s_waitcnt " ++ String.intercalate " " (vector ++ if lgkm then ["lgkmcnt(0)"] else []))
  | .smov dst src => some s!"s_mov_b32 {scalar dst}, {ssrc src}"
  | .smov64 dst src => do some s!"s_mov_b64 {pair dst}, {← ssrc64 src}"
  | .sop2 .subU32 dst a b => some s!"s_sub_u32 {scalar dst}, {ssrc a}, {ssrc b}"
  | .sand64 dst a b => do some s!"s_and_b64 {pair dst}, {← ssrc64 a}, {← ssrc64 b}"
  | .sop64 op dst a b => do
    let name ← match op with
      | .or => some "s_or_b64" | .andn2 => some "s_andn2_b64" | .xor => some "s_xor_b64" | _ => none
    some s!"{name} {pair dst}, {← ssrc64 a}, {← ssrc64 b}"
  | .scmp .ltI32 a b => some s!"s_cmp_lt_i32 {ssrc a}, {ssrc b}"
  | .cbranch .scc1 _ => some s!"s_cbranch_scc1 {label}"
  | .cbranch .scc0 _ => some s!"s_cbranch_scc0 {label}"
  | .trap id => some s!"s_trap {id}"
  | .readfirstlane dst src => some s!"v_readfirstlane_b32 {scalar dst}, v{src}"
  | .readlane dst src lane => some s!"v_readlane_b32 {scalar dst}, v{src}, {ssrc lane}"
  | .writelane dst src lane => some s!"v_writelane_b32 v{dst}, {ssrc src}, {ssrc lane}"
  | .mbcnt upper dst a b => some s!"v_mbcnt_{if upper then "hi" else "lo"}_u32_b32 v{dst}, {vsrc a}, {vsrc b}"
  | .vop1 op dst a => do some s!"{← vectorOp1 op} v{dst}, {vsrc a}"
  | .vop2 op dst a b => do some s!"{← vectorOp2 op} v{dst}, {vsrc a}, {vsrc b}"
  | .vcmp (.u32 compare) dst a b => some s!"v_cmp_{comparison compare}_u32 {pair dst}, {vsrc a}, {vsrc b}"
  | .vcmp (.i32 compare) dst a b => some s!"v_cmp_{comparison compare}_i32 {pair dst}, {vsrc a}, {vsrc b}"
  | .vcndmask dst a b mask => some s!"v_cndmask_b32 v{dst}, {vsrc a}, {vsrc b}, {pair mask}"
  | .fop2 _ op dst a b => do
    guard (!a.negative && !b.negative)
    let name ← match op with | .min => some "v_min_f32" | .max => some "v_max_f32" | _ => none
    some s!"{name} v{dst}, {vsrc a.source}, {vsrc b.source}"
  | .dsWrite64 addr data offset => some s!"ds_write_b64 v{addr}, v[{data}:{data + 1}] offset:{offset}"
  | .narrowLoad ⟨false, false, .word⟩ dst address => do
    let (space, addr, offset) ← vectorAddress address
    some s!"{if space = "ds" then "ds_read_u8" else "global_load_ubyte"} v{dst}, {addr}{offset}"
  | .narrowStore false false src address => do
    let (space, addr, offset) ← vectorAddress address
    if space = "ds" then some s!"ds_write_b8 {addr}, v{src}{offset}"
    else some s!"global_store_byte {addr}, v{src}{offset}"
  | .atomic .add result (.global addr offset) data _ =>
    match result with
    | some dst => some s!"global_atomic_add v{dst}, v[{addr}:{addr + 1}], v{data}, off offset:{offset} sc0"
    | none => some s!"global_atomic_add v[{addr}:{addr + 1}], v{data}, off offset:{offset}"
  | _ => none

def printAll (name label : String) (code : List Instr) : IO String := do
  match code.mapM (text label) with
  | some lines => pure (String.intercalate "; " lines)
  | none => throw (IO.userError s!"{name}: an instruction cannot be printed")

/-! Registers: `v40` value, `v41` and `v42` further operands, `v45` member mask, `s[50:51]` predicate, results in
`v48` and `s[54:55]`. The second site has the value `v47`, the predicate `s[94:95]` and the results `v49` and
`s[92:93]`. -/

def temporaries : Scratch := ⟨64, 64⟩

def Loop (target : Target) (s key : Nat) (body : List Instr) : List Instr × List Instr × List Instr :=
  (padded target (groupStart s) ++ idle Instr.maxStates,
    idle Instr.maxStates ++ padded target (groupTurn s key body) ++ idle Instr.maxStates ++ [.cbranch .scc1 0],
    idle Instr.maxStates ++ groupEnd s)

def printLoop (name : String) (before turn after : List Instr) : IO Unit := do
  IO.println s!"{name}\t{← printAll name "" before}; 1:; {← printAll name "1b" turn}; {← printAll name "" after}"

/-- A row at one instruction, for groups by member mask. -/
def printGrouped (target : Target) (name : String) (body : List Instr) : IO Unit := do
  let (before, turn, after) := Loop target 56 45 body
  printLoop name before turn after

def meeting : MeetingRegs := { s := 56, entered := 80, scratch := 82, c := 104, q := 84 }

/-- The same row for lanes that wait at two instructions. -/
def printSites (target : Target) (name : String) (body : List Instr) (words : Nat) (predicate result flag : Bool) :
    IO Unit := do
  let sync (arrived value p dst q : Nat) : SyncSite :=
    { arrived, members := .vgpr 45, words := ([VSrc.vgpr value, .vgpr 41, .vgpr 42] : List VSrc).take words
      predicate := if predicate then some p else none, dst := if result then some dst else none
      flag := if flag then some q else none }
  let sites := [sync 88 40 50 48 54, sync 90 47 94 49 92].map (·.site meeting.c meeting.q)
  let (before, turn, after) := Loop target meeting.s meeting.c body
  printLoop name (padded target (gatherCode sites meeting.entered meeting.scratch) ++ idle Instr.maxStates ++ before)
    turn (after ++ (idle Instr.maxStates ++ padded target (scatterCode sites meeting.entered meeting.scratch)))

def main (arguments : List String) : IO Unit := do
  let target ← match arguments with
    | ["gfx942"] => pure Target.gfx942
    | ["gfx950"] => pure Target.gfx950
    | _ => throw (IO.userError "expected gfx942 or gfx950")
  let (c, q) := (meeting.c, meeting.q)
  for (name, vote) in [("all", Vote.all), ("any", .any), ("uni", .uni)] do
    printGrouped target s!"vote_{name}" (vote.instrs temporaries 54 50)
    printSites target s!"site_vote_{name}" (vote.instrs temporaries (q + 2) q) 0 true false true
  printGrouped target "ballot" (ballotCode temporaries 48 50)
  printSites target "site_ballot" (ballotCode temporaries (c + 4) q) 0 true true false
  printGrouped target "elect" (electInstrs temporaries 48 54)
  printSites target "site_elect" (electInstrs temporaries (c + 4) (q + 2)) 0 false true true
  for (name, op, signed) in [("add", Reduction.add, false), ("min_u32", .min, false), ("min_s32", .min, true),
      ("max_u32", .max, false), ("max_s32", .max, true), ("and", .and, false), ("or", .or, false),
      ("xor", .xor, false)] do
    printGrouped target s!"redux_{name}" (reduceInstrs op signed temporaries 48 (.vgpr 40))
    printSites target s!"site_redux_{name}" (reduceInstrs op signed temporaries (c + 4) (.vgpr (c + 1))) 1 false true
      false
  for (name, least, abs) in [("min", true, false), ("max", false, false), ("min_abs", true, true),
      ("max_abs", false, true)] do
    printGrouped target s!"redux_f32_{name}" (reduceFloat target least abs temporaries 48 110 (.vgpr 40))
    printSites target s!"site_redux_f32_{name}"
      (reduceFloat target least abs temporaries (c + 4) (c + 2) (.vgpr (c + 1))) 1 false true false
  for (name, mode) in [("up", Shuffle.up), ("down", .down), ("bfly", .bfly), ("idx", .idx)] do
    printGrouped target s!"shfl_{name}" (mode.instrs temporaries 48 54 (.vgpr 40) (.vgpr 41) (.vgpr 42))
    printSites target s!"site_shfl_{name}"
      (mode.instrs temporaries (c + 4) (q + 2) (.vgpr (c + 1)) (.vgpr (c + 2)) (.vgpr (c + 3))) 3 false true true
  -- `v40 += v41` for `v42` turns.
  let counting : List Instr := [.vop2 .addU32 40 (.vgpr 41) (.vgpr 40), .vop2 .addU32 42 (.scalar (.lit (-1))) (.vgpr 42),
    .vcmp (.u32 .ne) 54 (.vgpr 42) (.scalar (.lit 0))]
  printLoop "guarded_loop" (padded target [.smov64 56 (.reg execReg)] ++ idle Instr.maxStates)
    (idle Instr.maxStates ++ padded target (counting ++ [.sand64 execReg (.reg execReg) (.reg 54)]) ++
      idle Instr.maxStates ++ [.cbranch .scc1 0])
    (idle Instr.maxStates ++ [.smov64 execReg (.reg 56)])
  IO.println s!"guarded_trap\t{← printAll "guarded_trap" "2f" (guardedTrap 56 50 2 0)}; 2:"
  -- Address `v40`, size `v41`.
  for bits in [8, 16, 32] do
    printLoop s!"st_bulk_{bits}" (padded target (bulkStart 64 56 bits (.vgpr 40) (.vgpr 41)) ++ idle Instr.maxStates)
      (idle Instr.maxStates ++ padded target (bulkTurn 64 56) ++ idle Instr.maxStates ++ [.cbranch .scc1 0])
      (idle Instr.maxStates ++ bulkEnd 56)
  -- Source `v[40:41]`, source size `v42`, destination `v43`. Eight lanes share a turn.
  let turns : List (BitVec 64) := (List.range 8).map fun turn => 0xff <<< (8 * turn)
  for size in [4, 8, 16] do
    let copy : AsyncCopy := { size, srcSize := .vgpr 42, src := fun k => .global 40 k, dst := fun k => .lds 43 k
                              temp := 64, entry := 56, saved := 58, below := 60 }
    IO.println s!"cp_async_{size}\t{← printAll "cp_async" "" (padded target (copy.code turns))}"
  IO.println s!"group_wait\t{← printAll "group_wait" "" [groupWait 0]}"
  -- Counter address `v[40:41]`, a one in `v42`, a zero in `v43`, the limit in `s50`.
  IO.println s!"arrive\t{← printAll "arrive" "" [.atomic .add none (.global 40 0) 42 0]}"
  printLoop "poll" [.nop 1] (pollTurn 43 44 40 52 (.reg 50) ++ [.cbranch .scc1 0]) [.nop 1]
