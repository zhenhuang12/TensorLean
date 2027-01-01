import AMDGPU.Lowering.Instr.ArriveRowSpec
import AMDGPU.Lowering.Instr.AsyncCopySpec
import AMDGPU.Lowering.Instr.BulkSpec
import AMDGPU.Lowering.Instr.ByteFloatSpec
import AMDGPU.Lowering.Instr.CopyGroupsSpec
import AMDGPU.Lowering.Instr.ClusterRowsSpec
import AMDGPU.Lowering.Instr.ClusterSyncSpec
import AMDGPU.Lowering.Instr.ConvertCellSpec
import AMDGPU.Lowering.Instr.ConvertFloatSpec
import AMDGPU.Lowering.Instr.ConvertOnceSpec
import AMDGPU.Lowering.Instr.CountBarrierSpec
import AMDGPU.Lowering.Instr.DivideDoubleSpec
import AMDGPU.Lowering.Instr.DivideFloatSpec
import AMDGPU.Lowering.Instr.DivergeSpec
import AMDGPU.Lowering.Instr.DoubleOrderSpec
import AMDGPU.Lowering.Instr.EncodableSpec
import AMDGPU.Lowering.Instr.GroupProductSpec
import AMDGPU.Lowering.Instr.GuardLoopSpec
import AMDGPU.Lowering.Instr.HalfOrderSpec
import AMDGPU.Lowering.Instr.LaunchRowsSpec
import AMDGPU.Lowering.Instr.MagnitudeRowsSpec
import AMDGPU.Lowering.Instr.ConvertSatSpec
import AMDGPU.Reconstruct.NumberedCodeSpec
import AMDGPU.Lowering.Instr.MathRowsSpec
import AMDGPU.Lowering.Instr.MatrixRowsSpec
import AMDGPU.Lowering.Instr.SwapLoopSpec
import AMDGPU.Lowering.Instr.Max3RowsSpec
import AMDGPU.Lowering.Instr.NarrowSpec
import AMDGPU.Lowering.Instr.OcpBytesSpec
import AMDGPU.Lowering.Instr.OnceRowsSpec
import AMDGPU.Lowering.Instr.PairRowsSpec
import AMDGPU.Lowering.Instr.PollSpec
import AMDGPU.Lowering.Instr.QuadBitsSpec
import AMDGPU.Lowering.Instr.QuadFloatSpec
import AMDGPU.Lowering.Instr.QuadHighSpec
import AMDGPU.Lowering.Instr.ReturnRowSpec
import AMDGPU.Lowering.Instr.SharedPollSpec
import AMDGPU.Lowering.Instr.SitesSpec
import AMDGPU.Lowering.Instr.WarpProductHalfSpec
import AMDGPU.Lowering.Instr.WideReduceSpec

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

def pair (low : Nat) : String :=
  if low = execReg then "exec" else if low = vccReg then "vcc" else s!"s[{low}:{low + 1}]"

def ssrc : SSrc → String
  | .reg index => scalar index
  | .lit value => literal value

def ssrc64 : SSrc64 → Option String
  | .reg low => some (pair low)
  | .lit value => if value = BitVec.allOnes 64 then some "-1" else if value = 0 then some "0" else none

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
  | .ashrrev => "v_ashrrev_i32"
  | .mulLoU32 => "v_mul_lo_u32"
  | .mulHiU32 => "v_mul_hi_u32"
  | .bcnt => "v_bcnt_u32_b32"
  | _ => none

def vectorOp3 : VOp3 → Option String
  | .add3 => "v_add3_u32"
  | .or3 => "v_or3_b32"
  | .bfi => "v_bfi_b32"
  | .bfeI32 => "v_bfe_i32"
  | .bfeU32 => "v_bfe_u32"
  | .lshlOr => "v_lshl_or_b32"
  | .perm => "v_perm_b32"
  | .addLshl => "v_add_lshl_u32"
  | _ => none

def vectorPair (low : Nat) : String := s!"v[{low}:{low + 1}]"

def fsrc (source : FSrc) : String := (if source.negative then "-" else "") ++ vsrc source.source

def fsrc64 (source : FSrc64) : Option String :=
  let sign := if source.negative then "-" else ""
  match source.source with
  | .vgpr low => some (sign ++ vectorPair low)
  | .scalar (.lit 0) => some (sign ++ "0")
  | .scalar (.lit 0x3ff0000000000000) => some (sign ++ "1.0")
  | .scalar (.lit 0x3fe0000000000000) => some (sign ++ "0.5")
  | _ => none

/-- An operand of a packed operation that is a register pair, and whether it is negated. -/
def packedSource (source : PkSrc) : Option (String × Nat) :=
  match source.low.source, source.high.source with
  | .vgpr low, .vgpr high => do
    guard (high = low + 1 && source.low.negative == source.high.negative)
    some (vectorPair low, source.low.negative.toNat)
  | _, _ => none

def packed (name : String) (dst : Nat) (sources : List PkSrc) : Option String := do
  let read ← sources.mapM packedSource
  let signs := String.intercalate "," (read.map (toString ·.2))
  some s!"{name} {vectorPair dst}, {String.intercalate ", " (read.map (·.1))} neg_lo:[{signs}] neg_hi:[{signs}]"

/-- Both halves of the operands of a packed binary16 operation, in their own places. -/
def halfPairs (name : String) (dst : Nat) (sources : List (HalfSrc × HalfSrc)) : Option String := do
  let read ← sources.mapM fun
    | (⟨.vgpr low, false, false⟩, ⟨.vgpr high, true, false⟩) => if low = high then some s!"v{low}" else none
    | _ => none
  some s!"{name} v{dst}, {String.intercalate ", " read}"

/-- The name of a binary64 operation and the number of its operands. -/
def doubleOp : F64Op → Option (String × Nat)
  | .add => some ("v_add_f64", 2) | .mul => some ("v_mul_f64", 2) | .fma => some ("v_fma_f64", 3)
  | .min => some ("v_min_f64", 2) | .max => some ("v_max_f64", 2) | .divFixup => some ("v_div_fixup_f64", 3)
  | .rcp => some ("v_rcp_f64", 1) | .sqrt => some ("v_sqrt_f64", 1) | .rsq => some ("v_rsq_f64", 1)
  | .trunc => some ("v_trunc_f64", 1) | .ceil => some ("v_ceil_f64", 1) | .rndne => some ("v_rndne_f64", 1)
  | .floor => some ("v_floor_f64", 1)
  | _ => none

def comparison : Lowering.Ops.Compare → String
  | .lt => "lt" | .eq => "eq" | .le => "le" | .gt => "gt" | .ne => "ne" | .ge => "ge"

def vectorAddress : Address → Option (String × String × String)
  | .lds addr offset => some ("ds", s!"v{addr}", s!" offset:{offset}")
  | .global addr offset => some ("global", s!"v[{addr}:{addr + 1}]", s!", off offset:{offset}")
  | _ => none

def registers (first count : Nat) : String := if count = 1 then s!"v{first}" else s!"v[{first}:{first + count - 1}]"

/-- The names of an atomic operation in global memory and in LDS. -/
def atomicOp : AtomicOp → Option (String × String)
  | .add => some ("add", "add_u32") | .inc => some ("inc", "inc_u32") | .dec => some ("dec", "dec_u32")
  | .smin => some ("smin", "min_i32") | .umin => some ("umin", "min_u32")
  | .smax => some ("smax", "max_i32") | .umax => some ("umax", "max_u32")
  | .and => some ("and", "and_b32") | .or => some ("or", "or_b32") | .xor => some ("xor", "xor_b32")
  | _ => none

def wideAtomicOp : WideAtomicOp → Option String
  | .add => some "add_x2" | .smin => some "smin_x2" | .umin => some "umin_x2" | .smax => some "smax_x2"
  | .umax => some "umax_x2" | .and => some "and_x2" | .or => some "or_x2" | .xor => some "xor_x2" | .inc => some "inc_x2"
  | .dec => some "dec_x2" | .addF64 _ => some "add_f64"
  | _ => none

def matrixName (form : MatrixForm) : Option String :=
  match form with
  | ⟨.f32, false, false, false⟩ => some "v_mfma_f32_16x16x4_f32"
  | ⟨.f16, false, false, false⟩ => some "v_mfma_f32_16x16x16_f16"
  | ⟨.bf16, false, false, false⟩ => some "v_mfma_f32_16x16x16_bf16"
  | ⟨.i8, false, false, false⟩ => some "v_mfma_i32_16x16x32_i8"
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
  | .sop2 .addU32 dst a b => some s!"s_add_u32 {scalar dst}, {ssrc a}, {ssrc b}"
  | .sop2 .andB32 dst a b => some s!"s_and_b32 {scalar dst}, {ssrc a}, {ssrc b}"
  | .sop2 .orB32 dst a b => some s!"s_or_b32 {scalar dst}, {ssrc a}, {ssrc b}"
  | .sop2 .subU32 dst a b => some s!"s_sub_u32 {scalar dst}, {ssrc a}, {ssrc b}"
  | .scselect32 dst a b => some s!"s_cselect_b32 {scalar dst}, {ssrc a}, {ssrc b}"
  | .sop2 .lshlB32 dst a b => some s!"s_lshl_b32 {scalar dst}, {ssrc a}, {ssrc b}"
  | .sop2 .minU32 dst a b => some s!"s_min_u32 {scalar dst}, {ssrc a}, {ssrc b}"
  | .sand64 dst a b => do some s!"s_and_b64 {pair dst}, {← ssrc64 a}, {← ssrc64 b}"
  | .sop64 op dst a b => do
    let name ← match op with
      | .or => some "s_or_b64" | .andn2 => some "s_andn2_b64" | .xor => some "s_xor_b64"
      | .nor => some "s_nor_b64" | .orn2 => some "s_orn2_b64"
    some s!"{name} {pair dst}, {← ssrc64 a}, {← ssrc64 b}"
  | .scmp .ltI32 a b => some s!"s_cmp_lt_i32 {ssrc a}, {ssrc b}"
  | .scmp .ltU32 a b => some s!"s_cmp_lt_u32 {ssrc a}, {ssrc b}"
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
  | .vcmp op dst a b => do
    let name ← match op with
      | .gtF32 => some "gt" | .eqF32 => some "eq" | .ordF32 => some "o" | .unordF32 => some "u" | _ => none
    some s!"v_cmp_{name}_f32 {pair dst}, {vsrc a}, {vsrc b}"
  | .vop3 op dst a b c => do some s!"{← vectorOp3 op} v{dst}, {vsrc a}, {vsrc b}, {vsrc c}"
  | .addCarry subtract dst carryOut a b carryIn =>
    let name := match subtract, carryIn with
      | false, none => "v_add_co_u32_e64" | false, some _ => "v_addc_co_u32_e64"
      | true, none => "v_sub_co_u32_e64" | true, some _ => "v_subb_co_u32_e64"
    some (s!"{name} v{dst}, {pair carryOut}, {vsrc a}, {vsrc b}" ++ (carryIn.map (", " ++ pair ·)).getD "")
  | .shift64 op dst amount (.vgpr low) =>
    let name := match op with | .lshl => "v_lshlrev_b64" | .lshr => "v_lshrrev_b64" | .ashr => "v_ashrrev_i64"
    some s!"{name} {vectorPair dst}, {vsrc amount}, {vectorPair low}"
  | .fop1 _ op dst a => do
    let name := match op with
      | .cvtF32F16 => "v_cvt_f32_f16" | .cvtF16F32 => "v_cvt_f16_f32" | .cvtF32I32 => "v_cvt_f32_i32"
      | .cvtF32U32 => "v_cvt_f32_u32" | .cvtI32F32 => "v_cvt_i32_f32" | .cvtU32F32 => "v_cvt_u32_f32"
      | .floor => "v_floor_f32" | .ceil => "v_ceil_f32" | .trunc => "v_trunc_f32" | .rndne => "v_rndne_f32"
      | .cvtF32Bf16 => "v_cvt_f32_bf16"
    some s!"{name} v{dst}, {fsrc a}"
  | .fop2 _ op dst a b => do
    let name ← match op with
      | .min => some "v_min_f32" | .max => some "v_max_f32" | .add => some "v_add_f32" | .mul => some "v_mul_f32"
      | .ldexp => some "v_ldexp_f32"
      | _ => none
    some s!"{name} v{dst}, {fsrc a}, {fsrc b}"
  | .fop3 _ .fma dst a b c => some s!"v_fma_f32 v{dst}, {fsrc a}, {fsrc b}, {fsrc c}"
  | .approx _ op dst a =>
    let name := match op with
      | .exp => "v_exp_f32" | .log => "v_log_f32" | .rcp => "v_rcp_f32" | .sqrt => "v_sqrt_f32" | .rsq => "v_rsq_f32"
      | .rcpIflag => "v_rcp_iflag_f32"
    some s!"{name} v{dst}, {vsrc a}"
  | .divScale _ dst mask value denominator numerator =>
    some s!"v_div_scale_f32 v{dst}, {pair mask}, {vsrc value}, {vsrc denominator}, {vsrc numerator}"
  | .divFmas _ dst a b c => some s!"v_div_fmas_f32 v{dst}, {vsrc a}, {vsrc b}, {vsrc c}"
  | .divFixup _ dst value denominator numerator =>
    some s!"v_div_fixup_f32 v{dst}, {vsrc value}, {vsrc denominator}, {vsrc numerator}"
  | .packFp8 _ false false dst a b none => some s!"v_cvt_pk_fp8_f32 v{dst}, v{a}, v{b}"
  | .unpackFp8 _ false dst src none => some s!"v_cvt_pk_f32_fp8 {vectorPair dst}, v{src}"
  | .fop3 _ .max3 dst a b c => some s!"v_max3_f32 v{dst}, {fsrc a}, {fsrc b}, {fsrc c}"
  | .packBf8 _ false false dst a b => some s!"v_cvt_pk_bf8_f32 v{dst}, v{a}, v{b}"
  | .pkF16 _ .max dst a b _ => halfPairs "v_pk_max_f16" dst [a, b]
  | .pkF16 _ .mul dst a b _ => halfPairs "v_pk_mul_f16" dst [a, b]
  | .f64 _ op dst a b c => do
    let (name, count) ← doubleOp op
    some s!"{name} {vectorPair dst}, {String.intercalate ", " (← ([a, b, c].take count).mapM fsrc64)}"
  | .f64Scale _ dst mask value denominator numerator => do
    some s!"v_div_scale_f64 {vectorPair dst}, {pair mask}, {← fsrc64 value}, {← fsrc64 denominator}, {← fsrc64 numerator}"
  | .f64Fmas _ dst a b c => do some s!"v_div_fmas_f64 {vectorPair dst}, {← fsrc64 a}, {← fsrc64 b}, {← fsrc64 c}"
  | .f64Ldexp _ dst a power => do some s!"v_ldexp_f64 {vectorPair dst}, {← fsrc64 a}, {vsrc power}"
  | .cvtIntF64 signed dst a => do some s!"v_cvt_{if signed then "i" else "u"}32_f64 v{dst}, {← fsrc64 a}"
  | .cvtF64Int signed dst a => some s!"v_cvt_f64_{if signed then "i" else "u"}32 {vectorPair dst}, {vsrc a}"
  | .cvtF32F64 _ false dst a => do some s!"v_cvt_f32_f64 v{dst}, {← fsrc64 a}"
  | .cvtF64F32 _ false dst a => some s!"v_cvt_f64_f32 {vectorPair dst}, {vsrc a}"
  | .vcmpLtF64 dst a b => do some s!"v_cmp_lt_f64 {pair dst}, {← fsrc64 a}, {← fsrc64 b}"
  | .vcmpF64 6 dst a b => do some s!"v_cmp_ge_f64 {pair dst}, {← fsrc64 a}, {← fsrc64 b}"
  | .pkSel2 _ .add dst a b => packed "v_pk_add_f32" dst [a, b]
  | .pkSel2 _ .mul dst a b => packed "v_pk_mul_f32" dst [a, b]
  | .pkSelFma _ dst a b c => packed "v_pk_fma_f32" dst [a, b, c]
  | .dsWrite64 addr data offset => some s!"ds_write_b64 v{addr}, v[{data}:{data + 1}] offset:{offset}"
  | .sload 1 dst base offset => some s!"s_load_dword {scalar dst}, {pair base}, {offset}"
  | .madU64 dst carry a b c =>
    some s!"v_mad_u64_u32 {vectorPair dst}, {pair carry}, {vsrc a}, {vsrc b}, {vectorPair c}"
  | .matrix _ form dst a b (.inl c) => do
    let (inputs, outputs) := (form.inputRegs, form.outputRegs)
    some s!"{← matrixName form} {registers dst outputs}, {registers a inputs}, {registers b inputs}, {registers c outputs}"
  | .load count dst address => do
    let (space, addr, offset) ← vectorAddress address
    let name ← match space, count with
      | "ds", 1 => some "ds_read_b32" | "ds", 2 => some "ds_read_b64"
      | "global", 1 => some "global_load_dword" | "global", 2 => some "global_load_dwordx2" | _, _ => none
    some s!"{name} {registers dst count}, {addr}{offset}"
  | .store 1 src address => do
    let (space, addr, offset) ← vectorAddress address
    some s!"{if space = "ds" then "ds_write_b32" else "global_store_dword"} {addr}, v{src}{offset}"
  | .narrowLoad ⟨short, false, .word⟩ dst address => do
    let (space, addr, offset) ← vectorAddress address
    let name := match space, short with
      | "ds", false => "ds_read_u8" | "ds", true => "ds_read_u16" | _, false => "global_load_ubyte" | _, true => "global_load_ushort"
    some s!"{name} v{dst}, {addr}{offset}"
  | .narrowStore short false src address => do
    let (space, addr, offset) ← vectorAddress address
    let name := match space, short with
      | "ds", false => "ds_write_b8" | "ds", true => "ds_write_b16" | _, false => "global_store_byte" | _, true => "global_store_short"
    some s!"{name} {addr}, v{src}{offset}"
  | .atomic .cmpswap (some dst) (.global addr offset) data compare => do
    -- The code word has room for one register pair.
    guard (compare = data + 1)
    some s!"global_atomic_cmpswap v{dst}, {vectorPair addr}, {vectorPair data}, off offset:{offset} sc0"
  | .atomic .cmpswap (some dst) (.lds addr offset) data compare => do
    some s!"ds_cmpst_rtn_b32 v{dst}, v{addr}, v{compare}, v{data} offset:{offset}"
  | .atomic op result address data _ => do
    let (globalName, sharedName) ← atomicOp op
    match address, result with
    | .global addr offset, some dst =>
      some s!"global_atomic_{globalName} v{dst}, {vectorPair addr}, v{data}, off offset:{offset} sc0"
    | .global addr offset, none => some s!"global_atomic_{globalName} {vectorPair addr}, v{data}, off offset:{offset}"
    | .lds addr offset, some dst =>
      let parts := sharedName.splitOn "_"
      some s!"ds_{parts.getD 0 ""}_rtn_{parts.getD 1 ""} v{dst}, v{addr}, v{data} offset:{offset}"
    | .lds addr offset, none => some s!"ds_{sharedName} v{addr}, v{data} offset:{offset}"
    | _, _ => none
  | .wideAtomic op none (.global addr offset) data _ => do
    some s!"global_atomic_{← wideAtomicOp op} {vectorPair addr}, {vectorPair data}, off offset:{offset}"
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

/-! Rows on registers only, with the prefix `value_`. Operands start at `v40`, a predicate operand is `s[30:31]`, results
start at `v54` and result predicates are `s[32:33]` and `s[34:35]`. -/

def printValue (target : Target) (name : String) (code : List Instr) : IO Unit := do
  IO.println s!"value_{name}\t{← printAll name "" (padded target (encodable 160 code))}"

def printCode (target : Target) (name : String) (code : Code) (operands : Nat) : IO Unit :=
  let place : Placement := { sources := (List.range operands).map (VSrc.vgpr <| 40 + ·), predicates := [30], dst := 54
                             masks := [32, 34].take code.masks.length, temp := 64, maskTemp := 36 }
  printValue target name (place.instrs code)

def signedName (signed : Bool) : String := if signed then "s" else "u"

def printQuads (target : Target) : IO Unit := do
  let four : List Arg := [.tmp 0, .tmp 1, .tmp 2, .tmp 3]
  printCode target "quad_add" { steps := quadCarry false 0 quadA quadB, words := four } 8
  printCode target "quad_sub" { steps := quadCarry true 0 quadA quadB, words := four } 8
  printCode target "quad_mullo" { steps := quadProduct, words := [.tmp 0, .tmp 17, .tmp 24, .tmp 27] } 8
  printCode target "quad_mad" quadMad 12
  printCode target "quad_neg" { steps := quadCarry true 0 (fun _ => .lit 0) quadA, words := four } 4
  printCode target "quad_shl" quadShl 5
  printCode target "quad_bfi" quadBfi 10
  printCode target "quad_brev" { steps := (List.range 4).map fun k => .op1 .bfrev (.src (3 - k)), words := four } 4
  printCode target "quad_popc" { steps := [.op2 .bcnt (.src 0) (.lit 0), .op2 .bcnt (.src 1) (.tmp 0),
    .op2 .bcnt (.src 2) (.tmp 1), .op2 .bcnt (.src 3) (.tmp 2)], words := [.tmp 3] } 4
  printCode target "quad_clz" { steps := quadZeros 0 quadA, words := [.tmp 10] } 4
  printCode target "quad_selp" { steps := quadSelect quadB quadA (.src 0), words := four } 8
  for signed in [false, true] do
    let sign := signedName signed
    printCode target s!"quad_mulhi_{sign}" (quadMulHi signed) 8
    printCode target s!"quad_min_{sign}" (quadChoice false false signed) 8
    printCode target s!"quad_max_{sign}" (quadChoice true false signed) 8
    printCode target s!"quad_maxrelu_{sign}" (quadChoice true true signed) 8
    printCode target s!"quad_abs_{sign}" (quadAbs signed) 4
    printCode target s!"quad_shr_{sign}" (quadShr signed) 5
    printCode target s!"quad_bfe_{sign}" (quadBfe signed) 6
    printCode target s!"quad_bfind_{sign}" (quadBfind signed false) 4
    printCode target s!"quad_shiftamt_{sign}" (quadBfind signed true) 4
    for compare in [Lowering.Ops.Compare.lt, .eq, .le, .gt, .ne, .ge] do
      printCode target s!"quad_setp_{comparison compare}_{sign}" (quadSetp compare signed) 8
    let direction := if signed then "sub" else "add"
    printCode target s!"quad_carry_{direction}"
      { steps := quadCarry signed 0 quadA quadB (some (.src 0)), words := four, masks := [3] } 8

def floatComparison : FloatCompare → String
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge" | .num => "num" | .nan => "nan"

def elementName : Element → String | .f32 => "f32" | .f16 => "f16" | .bf16 => "bf16" | .f64 => "f64"
def operationName : ElementOp → String | .fma => "fma" | .add => "add" | .sub => "sub" | .mul => "mul"

def printFloats (target : Target) : IO Unit := do
  let (a, b, c) := ((VSrc.vgpr 40, VSrc.vgpr 41), (VSrc.vgpr 42, VSrc.vgpr 43), (VSrc.vgpr 44, VSrc.vgpr 45))
  let double (name : String) (code : Code) := printValue target name (orderDoubles 40 42 64 36 ++
    (doublePlacement 54 ([32, 34].take code.masks.length) 40 42 64 36).instrs code)
  let halves (name : String) (element : Element) (code : Code) := printValue target name (widenHalves target element 64 a.1 b.1 ++
    (halfPlacement 54 ([32, 34].take code.masks.length) a.1 b.1 64 36).instrs code)
  for unordered in [false, true] do
    for compare in [FloatCompare.eq, .ne, .lt, .le, .gt, .ge, .num, .nan] do
      let suffix := s!"{floatComparison compare}_{if unordered then "unordered" else "ordered"}"
      double s!"setp_f64_{suffix}" (compare.doubleCode unordered)
      for element in [Element.f16, .bf16] do
        halves s!"setp_{elementName element}_{suffix}" element (compare.halfCode unordered)
        halves s!"setp_{elementName element}x2_{suffix}" element (compare.packedCode unordered)
      printCode target s!"setp_f32x2_{suffix}" (compare.pairCode unordered) 4
  for most in [false, true] do
    let name := if most then "max" else "min"
    double s!"{name}_f64" (doubleExtreme most)
    for element in [Element.f16, .bf16] do
      halves s!"{name}_{elementName element}" element (halfExtreme most)
      halves s!"{name}_{elementName element}x2" element (packedExtreme most)
  for op in [ElementOp.fma, .add, .sub, .mul] do
    for sat in [false, true] do
      let suffix := if sat then "_sat" else ""
      let sources := [a.1, b.1, c.1].take (OnceOp.fused op).arity
      let single := match op with
        | .fma => .fop3 target .fma 54 ⟨a.1, false⟩ ⟨b.1, false⟩ ⟨c.1, false⟩
        | .add => FloatBinary.add.instr target 54 a.1 b.1
        | .sub => FloatBinary.sub.instr target 54 a.1 b.1
        | .mul => FloatBinary.mul.instr target 54 a.1 b.1
      printValue target s!"{operationName op}_f32{suffix}" (single :: if sat then
        [.fop2 target .max 54 ⟨.vgpr 54, false⟩ ⟨.scalar (.lit 0), false⟩,
          .fop2 target .min 54 ⟨.vgpr 54, false⟩ ⟨.scalar (.lit 0x3f800000), false⟩] else [])
      printValue target s!"{operationName op}_f64{suffix}" (elementCode target op .f64 sat 54 a b c 64 36)
      for element in [Element.f16, .bf16] do
        let code := (OnceOp.fused op).code target element sat
        printValue target s!"{operationName op}_{elementName element}{suffix}" (code 64 36 54 sources)
        printValue target s!"{operationName op}_{elementName element}x2{suffix}" (halvesRow (code 70 36) 54 64 sources)
      printValue target s!"{operationName op}_f32x2{suffix}" (pairCodeOf target op sat 54 a b c)

def roundName : IntegerRound → String | .nearest => "rni" | .zero => "rzi" | .down => "rmi" | .up => "rpi"

/-- Rows with one operand, division, `min.xorsign.abs` and the FP8 conversions. -/
def printConversions (target : Target) : IO Unit := do
  let (a, b) := (VSrc.vgpr 40, VSrc.vgpr 42)
  let single := [Element.f32, .f16, .bf16]
  let short := [Element.f16, .bf16]
  let rounds := [IntegerRound.nearest, .zero, .down, .up]
  let operations := [("copy", WordOp.copy)] ++ rounds.map (fun mode => (roundName mode, .integral mode)) ++
    [("ex2", .approx .exp), ("lg2", .approx .log), ("rcp", .approx .rcp), ("sqrt", .approx .sqrt), ("rsqrt", .approx .rsq)]
  for (name, op) in operations do
    for source in single do
      for result in single do
        printValue target s!"unary_{name}_{elementName source}_{elementName result}" (unaryCode target op source result false 54 a 64 36)
    for source in short do
      for result in short do
        printValue target s!"unary_{name}_{elementName source}x2_{elementName result}x2" (packedUnaryCode target op source result 54 a 64 36)
  for (name, op) in [("exp", MathRow.exp), ("lg2", .log2), ("log", .log), ("sqrt", .sqrt), ("rsqrt", .rsqrt), ("tanh", .tanh)] do
    for element in single do
      printValue target s!"math_{name}_{elementName element}" (mathCode target op element false 54 a 64 36)
    for element in short do
      printValue target s!"math_{name}_{elementName element}x2" (packedMath target op element 54 a 64 36)
  -- `cvt.sat` from an integer, whose words are at `v40`. The result of `.f64` has the high word in `v55`.
  let zero : VSrc := .scalar (.lit 0)
  for signed in [false, true] do
    for (bits, above, words) in [(8, 24, (zero, zero, zero, a)), (16, 16, (zero, zero, zero, a)), (32, 0, (zero, zero, zero, a)),
        (64, 0, (zero, zero, a, .vgpr 41)), (128, 0, (a, .vgpr 41, b, .vgpr 43))] do
      for result in single ++ [.f64] do
        let (low, dst) := if result = .f64 then ([Instr.vop1 .mov 54 zero], 55) else ([], 54)
        printValue target s!"sat_{signedName signed}{bits}_{elementName result}"
          (positiveCode signed above words.1 words.2.1 words.2.2.1 words.2.2.2 64 36 ++
            ([.vcndmask dst zero (.scalar (.lit result.oneWord)) 36] ++ low))
  for signed in [false, true] do
    for (width, bits) in [(ShortWidth.w8, 8), (.w16, 16), (.w32, 32)] do
      for mode in rounds do
        for source in single do
          printValue target s!"integer_{roundName mode}_{elementName source}_{signedName signed}{bits}"
            (toIntegerCode target source mode width signed 54 a 64)
    for result in [Element.f32, .f16] do
      printValue target s!"float_{signedName signed}32_{elementName result}" (fromIntegerCode target signed result 54 a 64 36)
    for result in [RegWidth.w16, .w32, .w64] do
      printCode target s!"byte_{signedName signed}8_{result.bits}" (convertByte signed result) 1
  let widths := [IntegerWidth.w8, .w16, .w32, .w64, .w128]
  let kindName (kind : IntegerKind) := s!"{signedName kind.signed}{kind.width.bits}"
  let kinds := [false, true].flatMap fun signed => widths.map (IntegerKind.mk signed)
  for source in kinds do
    for result in kinds do
      for register in widths do
        if 32 ≤ register.bits ∧ result.width.bits ≤ register.bits then
          printCode target s!"cell_{kindName source}_{kindName result}_{register.bits}" (convertCell source result register.regs) source.width.regs
  for sat in [false, true] do
    let suffix := if sat then "_sat" else ""
    for element in single do
      printValue target s!"div_{elementName element}{suffix}" (OnceOp.div.code target element sat 64 36 54 [a, b])
    for element in short do
      printValue target s!"div_{elementName element}x2{suffix}" (halvesRow (OnceOp.div.code target element sat 70 36) 54 64 [a, b])
    printValue target s!"div_f32x2{suffix}"
      (pairRow (OnceOp.div.code target .f32 sat 66 36) 54 64 [.vgpr 40, .vgpr 42] [.vgpr 41, .vgpr 43])
  for element in short do
    let halves (name : String) (code : Code) := printValue target name (widenHalves target element 64 a b ++
      (halfPlacement 54 [] a b 64 36).instrs code)
    halves s!"minabs_{elementName element}" smallerHalf
    halves s!"minabs_{elementName element}x2" smallerHalves
  printValue target "minabs_f32" (Placement.instrs { sources := [a, b], predicates := [], dst := 54, masks := [], temp := 64, maskTemp := 36 }
    smallerMagnitude)
  printCode target "minabs_f64" smallerDouble 4
  let pairOperations := operations.map (fun (name, op) => (s!"unary_{name}_f32x2_f32x2", PairOp.unary op)) ++
    [("minabs_f32x2", .smallerMagnitude), ("min_f32x2", .binary .min), ("max_f32x2", .binary .max)]
  for (name, op) in pairOperations do
    printValue target name (pairRow (op.code target 64 36) 54 72 [.vgpr 40, .vgpr 42] [.vgpr 41, .vgpr 43])
  printValue target "packbytes" (packBytes target 54 64 a b)
  printValue target "unpackbytes" (unpackBytes target 54 64 40)
  printCode target "unpackbytes_e5m2" unpackShortFloats 1

/-- The rows of `.f64`, conversions that round once, and the OCP byte formats. -/
def printDoubles (target : Target) : IO Unit := do
  let rounds := [IntegerRound.nearest, .zero, .down, .up]
  let widths := [ShortWidth.w8, .w16, .w32]
  printValue target "div_f64" (divideExact target 54 40 42 64 36)
  printValue target "max3_f64" (doubleMax3 target 54 40 42 44 64)
  for element in [Element.f16, .bf16] do
    printValue target s!"max3_{elementName element}x2" (halfMax3 target element 54 40 42 44 64)
  for result in [Element.f32, .f16, .bf16] do
    printValue target s!"once_f64_{elementName result}" (fromDouble target result 54 40 64 36)
    for signed in [false, true] do
      for width in widths do
        printValue target s!"once_{signedName signed}{width.bits}_{elementName result}"
          (fromShort target width signed result 54 (.vgpr 40) 64 36)
      printValue target s!"once_{signedName signed}64_{elementName result}" (fromWide target signed result 54 40 64 36)
  for signed in [false, true] do
    for result in [Element.f32, .f16, .bf16] do
      printValue target s!"once_{signedName signed}128_{elementName result}"
        (quadToDouble target signed false 40 64 60 ++ narrowOnce target result 54 64 60)
    printValue target s!"once_{signedName signed}128_f64"
      (quadToDouble target signed true 40 64 60 ++ copyWords 54 [.vgpr 64, .vgpr 65])
    for mode in rounds do
      printValue target s!"clamp_{roundName mode}_f64_{signedName signed}128" (doubleToQuad target mode signed 54 40 64 60)
      for source in [Element.f32, .f16, .bf16] do
        printValue target s!"clamp_{roundName mode}_{elementName source}_{signedName signed}128"
          (widenElement target source 82 (.vgpr 40) (.vgpr 41) ++ doubleToQuad target mode signed 54 82 64 60)
  for mode in rounds do
    printValue target s!"integral_{roundName mode}_f64"
      [.f64 target mode.opcode64 54 (doubleRegister 40) (doubleLiteral 0) (doubleLiteral 0)]
    for signed in [false, true] do
      for width in widths do
        printValue target s!"clamp_{roundName mode}_f64_{signedName signed}{width.bits}"
          [.f64 target mode.opcode64 64 (doubleRegister 40) (doubleLiteral 0) (doubleLiteral 0),
            .cvtIntF64 signed 64 (doubleRegister 64),
            .vop2 (if signed then .minI32 else .minU32) 64 (.scalar (.lit (BitVec.ofInt 32 (width.high signed)))) (.vgpr 64),
            .vop2 (if signed then .maxI32 else .maxU32) 54 (.scalar (.lit (BitVec.ofInt 32 (width.low signed)))) (.vgpr 64)]
      for source in [Element.f64, .f32, .f16, .bf16] do
        printValue target s!"clamp_{roundName mode}_{elementName source}_{signedName signed}64"
          (widenElement target source 64 (.vgpr 40) (.vgpr 41) ++ doubleToPair target mode signed 54 64 66)
  for signed in [false, true] do
    printValue target s!"once_{signedName signed}32_f64" [.cvtF64Int signed 54 (.vgpr 40)]
    printValue target s!"once_{signedName signed}64_f64" (pairToDouble target signed 54 40 64)
  -- An integer rounding or none, with and without a clamp.
  for source in [Element.f64, .f32, .f16, .bf16] do
    for (name, mode) in [("none", none), ("rni", some IntegerRound.nearest), ("rmi", some .down)] do
      for sat in [false, true] do
        let form := s!"modify_{elementName source}_{name}_{if sat then "sat" else "plain"}"
        for result in [Element.f32, .f16, .bf16] do
          printValue target s!"{form}_{elementName result}"
            (modifyDouble target source mode sat (.vgpr 40) (.vgpr 41) 64 36 ++ narrowOnce target result 54 64 36)
        printValue target s!"{form}_f64" (modifyDouble target source mode sat (.vgpr 40) (.vgpr 41) 54 36)
  printValue target "reciprocal_f64" (reciprocalDouble target 54 40 64 36)
  for (name, op) in [("rcp", F64Op.rcp), ("sqrt", .sqrt), ("rsqrt", .rsq)] do
    printValue target s!"root_{name}_f64" [.f64 target op 54 (doubleRegister 40) (doubleLiteral 0) (doubleLiteral 0)]
  printValue target "ocppack_e4m3" (packOcp target .e4m3 54 64 (.vgpr 40) (.vgpr 42))
  printValue target "ocppack_e5m2" (packOcp target .e5m2 54 64 (.vgpr 40) (.vgpr 42))
  printValue target "ocpunpack_e4m3" (unpackOcp target 54 64 (.vgpr 40))

/-- The binary rows of 8 and 16 bits. -/
def printNarrow (target : Target) : IO Unit := do
  for (name, op) in [("add", Binary.add), ("sub", .sub), ("mullo", .mulLo), ("mulhi", .mulHi), ("min", .min), ("max", .max), ("and", .and),
      ("or", .or), ("xor", .xor), ("maxrelu", .maxRelu)] do
    for signed in [false, true] do
      for bits in [8, 16] do
        printValue target s!"narrow_{name}_{signedName signed}{bits}" (narrowBinary op signed bits 54 (.vgpr 40) (.vgpr 44) 64 36)

/-! Rows of a whole wave with memory, with the prefix `wave_`, for `isa_row_memory.py`. `v[40:41]` is a global address, `v42`
is a shared address, further operands follow. Results start at `v56`, and a result predicate is `s[30:31]`. -/

/-- `padded` compares every pair of instructions, so long code gets its wait states in parts. `JoinedExpected` allows the
parts to follow each other after idle states. -/
def paddedParts (target : Target) (code : List Instr) : List Instr :=
  List.intercalate (idle Instr.maxStates) ((code.toChunks 48).map (padded target))

def printWave (target : Target) (name : String) (code : List Instr) : IO Unit := do
  IO.println s!"wave_{name}\t{← printAll name "" (paddedParts target (encodable 160 code))}"

def printTransfers (target : Target) : IO Unit := do
  let lit (value : Word) : VSrc := .scalar (.lit value)
  let transfer (pieces : List Piece) : Lowering.Rows.Transfer :=
    { low := .vgpr 40, high := .vgpr 41, shared := .vgpr 42, pieces, v := 64, s := 60 }
  -- A copy of `v43` items of `size` bytes, of which there are at most `most`.
  let line (size most : Nat) : Lowering.Rows.Transfer := transfer <| (List.range most).map fun k =>
    { axes := [⟨lit 0, .vgpr 43, lit (BitVec.ofNat 32 size), lit 0, k⟩], out := size * k }
  printWave target "bulk_load" ((line 1 12).code true false)
  printWave target "bulk_store" ((line 1 12).code false false)
  -- A box of 3 by 2 elements of two bytes, from the coordinates `v43` and `v44` of a tensor of `v45` by `v46`
  -- elements, whose rows are `v[47:48]` bytes apart. The swizzle exchanges the halves of 16 bytes.
  let box : Lowering.Rows.Transfer := transfer <| (List.range 12).map fun k =>
    { axes := [⟨.vgpr 43, .vgpr 45, lit 2, lit 0, k / 2 % 3⟩, ⟨.vgpr 44, .vgpr 46, .vgpr 47, .vgpr 48, k / 6⟩,
        ⟨lit 0, lit 2, lit 1, lit 0, k % 2⟩], out := k ^^^ 8 }
  printWave target "tensor_load" (box.code true true)
  printWave target "tensor_store" (box.code false false)
  for (name, op) in [("add", AtomicOp.add), ("inc", .inc), ("dec", .dec), ("smin", .smin), ("umin", .umin), ("smax", .smax),
      ("umax", .umax), ("and", .and), ("or", .or), ("xor", .xor)] do
    printWave target s!"reduce_{name}_32" ((line 4 3).reduceCode op)
  for (name, op) in [("add", WideAtomicOp.add), ("inc", .inc), ("dec", .dec), ("smin", .smin), ("umin", .umin), ("smax", .smax),
      ("umax", .umax), ("and", .and), ("or", .or), ("xor", .xor), ("fadd", .addF64 target)] do
    printWave target s!"reduce_{name}_64" ((line 8 3).wideReduceCode op)

/-- Atomic operations by a loop with `cmpswap`. The address is `v[40:41]` or `v42`, the bit offset of the element `v43`, and the
operands are `v44` and `v45`. The word before the change goes to `v56`. The global `cmpswap` reads the new word and the word
to compare from one register pair, so `seen` follows `fresh`. -/
def printSwaps (target : Target) : IO Unit := do
  let loop (name : String) (regs : SwapRegs) (compute : List Instr) : IO Unit :=
    printLoop s!"wave_{name}" ([.smov64 58 (.reg execReg), .vop1 .mov regs.seen (.vgpr 56)] ++ idle Instr.maxStates)
      (idle Instr.maxStates ++ paddedParts target (encodable 160 (regs.turn compute)) ++ idle Instr.maxStates ++ [.cbranch .scc1 0])
      ([.smov64 execReg (.reg 58)] ++ idle Instr.maxStates ++ [.vop1 .mov 56 (.vgpr regs.seen)])
  for (space, place) in [(Space.global, "global"), (.lds, "lds")] do
    let regs (fresh : Nat) : SwapRegs := { space, addr := if space = .lds then 42 else 40, seen := fresh + 1, fresh, old := 90, p := 60 }
    for (name, op) in [("add", Lowering.Rows.Atom.add), ("inc", .inc), ("dec", .dec), ("min", .min), ("max", .max), ("and", .and),
        ("or", .or), ("xor", .xor), ("exch", .exch), ("cas", .cas)] do
      for (width, bits) in [(ShortWidth.w8, 8), (.w16, 16)] do
        for signed in [false, true] do
          loop s!"swap_{place}_{name}_{signedName signed}{bits}" (regs 70) (shortCode op width signed 71 43 44 45 64 62)
    for element in [Element.f16, .bf16] do
      loop s!"swap_{place}_fadd_{elementName element}" (regs 78) (halfSumCode target element 79 43 44 65 62)
    loop s!"swap_{place}_fadd_f32" (regs 70) [.fop2 target .add 70 ⟨.vgpr 71, false⟩ ⟨.vgpr 44, false⟩]

def printWarps (target : Target) : IO Unit := do
  for trans in [false, true] do
    let suffix := if trans then "_trans" else ""
    for count in [1, 2, 4] do
      let move (first : Nat) : MatrixMove := { trans, count, addr := 42, regs := (first + ·), v := 64, s := 60 }
      printWave target s!"ldmatrix_x{count}{suffix}" (move 56).loadCode
      printWave target s!"stmatrix_x{count}{suffix}" (move 43).storeCode
  for (name, shape, brain) in [("k16_f16", WarpMma.k16, false), ("k16_bf16", .k16, true), ("k8_f16", .k8, false),
      ("k8_bf16", .k8, true), ("k8wide_f32", .k8Wide, false)] do
    let row : WarpProduct := { shape, brain, clamp := false, target, a := (40 + ·), b := (44 + ·), c := (46 + ·), dst := (56 + ·)
                               v := 64, s := 60 }
    printWave target s!"mma_{name}" row.code
    if name.endsWith "_f16" then
      printWave target s!"mma_{name}_half" ({ row, c := (46 + ·), dst := (56 + ·), w := 80 } : WarpProductHalf).code
  -- 32 rows and 16 columns in two tiles. A lane has eight columns of one row.
  let tile (tiles regs : Nat) : TileMove :=
    { form := { format := .f16, large := false }, tiles := fun p _ => tiles + 4 * p, count := 8
      place := fun item lane => (lane.val % 32, 8 * (lane.val / 32) + item), regs := (regs + ·), v := 64, s := 60 }
  printWave target "tile_load" (tile 40 56).loadCode
  printWave target "tile_store" ((tile 56 40).storeCode (List.finRange 64))

/-- `wgmma`. The descriptors are `v[40:41]` and `v[42:43]`, or `v[44:45]` for the second factor after a first factor in `v40` to
`v43`. `scale-d` is `v46 ≠ 0`. The accumulators start with the words from `v48` on. With 12 of them, `v56` to `v63` are those from
item 4 on, because the kernel stores only these registers. -/
def printGroupProducts (target : Target) : IO Unit := do
  let product (a b : FactorType) (kMajorA : Option Bool) (kMajorB : Bool) (negateA negateB upper : Bool) (count : Nat) : GroupProduct :=
    let second := if kMajorA.isSome then 42 else 44
    { target, a, b, depth := 32 / a.bytes, lowB := .vgpr second, highB := .vgpr (second + 1), kMajorB, negateA, negateB, upper, count
      placeA := match kMajorA with
        | some kMajor => .memory (.vgpr 40) (.vgpr 41) kMajor
        | none => .registers (40 + ·)
      scale := 50, dst := fun item => if count = 8 then 56 + item else if item < 4 then 72 + item else 52 + item, v := 80, s := 60 }
  for (name, row) in [("f16_f16", product .f16 .f16 (some true) true false false false 8),
      ("f16_f16_trans_nega_upper", product .f16 .f16 (some false) false true false true 8),
      ("f16_f16_regs_negb_upper", product .f16 .f16 none true false true true 8),
      ("f16_f16_regs_n24", product .f16 .f16 none true false false false 12),
      ("bf16_bf16_transb_negb", product .bf16 .bf16 (some true) false false true false 8),
      ("bf16_bf16_regs", product .bf16 .bf16 none true false false false 8),
      ("tf32_tf32_nega", product .tf32 .tf32 (some true) true true false false 8),
      ("tf32_tf32_regs_upper", product .tf32 .tf32 none true false false true 8),
      ("e4m3_e5m2", product .e4m3 .e5m2 (some true) true false false false 8),
      ("e5m2_e4m3_regs_nega_negb", product .e5m2 .e4m3 none true true true false 8),
      ("e4m3_e4m3_nega_upper", product .e4m3 .e4m3 (some true) true true false true 8),
      ("e5m2_e5m2", product .e5m2 .e5m2 (some true) true false false false 8),
      ("s8_s8", product .s8 .s8 (some true) true false false false 8),
      ("u8_u8_upper", product .u8 .u8 (some true) true false false true 8),
      ("s8_u8_regs", product .s8 .u8 none true false false false 8),
      ("u8_s8_regs_n24", product .u8 .s8 none true false false false 12)] do
    let start := (List.range 8).map fun index => Instr.vop1 .mov (56 + index) (.vgpr (48 + index))
    printWave target s!"wgmma_{name}" (.vcmp (.u32 .ne) row.scale (.scalar (.lit 0)) (.vgpr 46) :: start ++ row.code)

def printSynchronization (target : Target) : IO Unit := do
  printWave target "mbarrier_init" [.store 1 43 (.lds 42 0), waitAll]
  printWave target "mbarrier_arrive" (arriveCode (some 56) 43 42)
  printWave target "mbarrier_test" (testCode 43 42 56 57 30 60 (.vgpr 44) (.vgpr 45))
  -- Limit `v43`, address `v42`, a zero `v44`, expected arrivals `v45`, parity `v48`, result `s[52:53]`.
  IO.println s!"round_arrive\t{← printAll "round_arrive" "" (padded target (arriveCode none 43 42))}"
  IO.println s!"round_test\t{← printAll "round_test" "" (padded target (testCode 44 42 46 47 52 60 (.vgpr 45) (.vgpr 48)))}"
  -- Two stores, `bar.warp.sync`, and loads from the addresses of another lane.
  printWave target "warp_sync" [.store 1 43 (.global 40 0), .store 1 44 (.lds 42 0), waitAll, .load 1 56 (.global 46 0),
    .load 1 57 (.lds 45 0), waitAll]
  -- `s[40:41]` is the address of the implicit arguments.
  printWave target "extent" <| [(Lowering.HiddenArg.blockCount .x, 0), (.blockCount .y, 4), (.blockCount .z, 8), (.groupSize .x, 12),
      (.groupSize .y, 14), (.groupSize .z, 16)].zipIdx.flatMap fun ((hidden, offset), index) =>
    extentCode hidden offset (56 + index) 60 40

def sizeName (size : Dim3) : String := s!"{size.x}x{size.y}x{size.z}"

/-- The cluster registers, for clusters of several sizes. `s[42:44]` holds `%ctaid`. -/
def printClusters (target : Target) : IO Unit := do
  for size in [(⟨1, 1, 1⟩ : Dim3), ⟨2, 2, 1⟩, ⟨3, 1, 2⟩] do
    let all := fun (register : GridAxis → ClusterRegister) => [GridAxis.x, .y, .z].map register
    for (name, registers) in [("rank", [ClusterRegister.rank, .ranks]), ("inner", all .inner), ("extent", all .extent),
        ("cluster", all .cluster)] do
      printWave target s!"cluster_{name}_{sizeName size}"
        (registers.zipIdx.flatMap fun (register, index) => register.code size 42 (56 + index) 64)
    printWave target s!"cluster_count_{sizeName size}" <|
      [(Lowering.HiddenArg.blockCount .x, 0, size.x), (.blockCount .y, 4, size.y), (.blockCount .z, 8, size.z)].zipIdx.flatMap
        fun ((hidden, offset, c), index) =>
          extentCode hidden offset 64 60 40 ++ (divideConstant c 64 ++ [.vop1 .mov (56 + index) (.vgpr 65)])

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
  -- `s[50:51]` holds the lanes that end, and the wave ends at `2` with its last lane.
  IO.println s!"end_lanes\t{← printAll "end_lanes" "2f" (returnCode target 56 54 50 ++ [.cbranch .scc0 0])}"
  -- The sides of a branch on `s[50:51]`. On both the lanes of `s[48:49]` end. In `end_side_exec` the branch asks for active lanes instead of live ones.
  IO.println s!"side_first\t{← printAll "side_first" "" (sideCode target 58 50 true)}"
  IO.println s!"side_other\t{← printAll "side_other" "" (sideCode target 58 50 false)}"
  IO.println s!"side_join\t{← printAll "side_join" "" (padded target (rejoin 58 54) ++ idle Instr.maxStates)}"
  IO.println s!"end_side\t{← printAll "end_side" "2f" (returnCode target 56 54 48 ++ [.cbranch .scc0 0])}"
  let onlyExec : List Instr := [.sand64 56 (.reg 48) (.reg execReg), .sop64 .andn2 54 (.reg 54) (.reg 56), .sop64 .andn2 execReg (.reg execReg) (.reg 56)]
  IO.println s!"end_side_exec\t{← printAll "end_side_exec" "2f" (padded target onlyExec ++ idle Instr.maxStates ++ [.cbranch .scc0 0])}"
  IO.println s!"announced\t{← printAll "announced" "" [waitAll]}"
  IO.println s!"group_wait\t{← printAll "group_wait" "" [groupWait 0]}"
  IO.println s!"group_wait_2\t{← printAll "group_wait_2" "" [groupWait 2]}"
  -- Counter address `v[40:41]`, a one in `v42`, a zero in `v43`, the limit in `s50`.
  IO.println s!"arrive\t{← printAll "arrive" "" [.atomic .add none (.global 40 0) 42 0]}"
  -- The same as a whole row, and the read of a word at `v[48:49]` that another workgroup has written.
  IO.println s!"cluster_arrive\t{← printAll "cluster_arrive" "" [waitAll, arriveInstr 42 40]}"
  IO.println s!"cluster_read\t{← printAll "cluster_read" "" [.atomic .add (some 50) (.global 48 0) 43 0, waitAll]}"
  printLoop "poll" [.nop 1] (pollTurn 43 44 40 52 (.reg 50) ++ [.cbranch .scc1 0]) [.nop 1]
  -- `barrier.sync id, count` with 2 arrivals in a round, which `s51` holds. Limit `v43`, address `v42`, a zero in `v44`.
  let barrier : CountRegs := { blank := 44, limit := 43, addr := 42, old := 46, expected := 51, s := 54, t := 55, base := 50 }
  printLoop "count_sync" (padded target (arriveCode (some 46) 43 42 ++ barrier.origin 2) ++ [.nop 1])
    (barrier.turn ++ [.cbranch .scc1 0]) [.nop 1]
  -- `barrier.sync id` without a count for four warps, whose words are at the start of LDS, and the end of a warp. A zero in `v44`.
  let words : WarpRegs := { blank := 44, addr := 42, value := 46, want := 51, t := 54, low := 55, flag := 56, base := 0 }
  for warp in List.range 4 do
    let arrival ← printAll "numbered" "" (padded target (words.arrive 4 warp) ++ idle Instr.maxStates)
    let waits ← (List.range 4).mapM fun other =>
      printAll "numbered" "1b" (padded target (words.watch other) ++ idle Instr.maxStates ++ [.cbranch .scc1 0])
    IO.println s!"numbered_sync_{warp}\t{"; 1:; ".intercalate (arrival :: waits)}"
    IO.println s!"numbered_leave_{warp}\t{← printAll "numbered" "" (padded target (words.leave warp))}"
  printQuads target
  printNarrow target
  printFloats target
  printConversions target
  printDoubles target
  printTransfers target
  printSwaps target
  printWarps target
  printGroupProducts target
  printSynchronization target
  printClusters target
