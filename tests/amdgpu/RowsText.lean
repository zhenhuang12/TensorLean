import AMDGPU.Lowering.Instr.AsyncCopySpec
import AMDGPU.Lowering.Instr.BulkSpec
import AMDGPU.Lowering.Instr.ByteFloatSpec
import AMDGPU.Lowering.Instr.CopyGroupsSpec
import AMDGPU.Lowering.Instr.DivideFloatSpec
import AMDGPU.Lowering.Instr.DoubleOrderSpec
import AMDGPU.Lowering.Instr.EncodableSpec
import AMDGPU.Lowering.Instr.GuardLoopSpec
import AMDGPU.Lowering.Instr.HalfOrderSpec
import AMDGPU.Lowering.Instr.MagnitudeRowsSpec
import AMDGPU.Lowering.Instr.PairRowsSpec
import AMDGPU.Lowering.Instr.PollSpec
import AMDGPU.Lowering.Instr.QuadBitsSpec
import AMDGPU.Lowering.Instr.QuadHighSpec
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

def pair (low : Nat) : String :=
  if low = execReg then "exec" else if low = vccReg then "vcc" else s!"s[{low}:{low + 1}]"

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
  | .lshlOr => "v_lshl_or_b32"
  | _ => none

def vectorPair (low : Nat) : String := s!"v[{low}:{low + 1}]"

def fsrc (source : FSrc) : String := (if source.negative then "-" else "") ++ vsrc source.source

def fsrc64 (source : FSrc64) : Option String :=
  let sign := if source.negative then "-" else ""
  match source.source with
  | .vgpr low => some (sign ++ vectorPair low)
  | .scalar (.lit 0) => some (sign ++ "0")
  | .scalar (.lit 0x3ff0000000000000) => some (sign ++ "1.0")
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
      | .or => some "s_or_b64" | .andn2 => some "s_andn2_b64" | .xor => some "s_xor_b64"
      | .nor => some "s_nor_b64" | .orn2 => some "s_orn2_b64"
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
    some s!"{name} v{dst}, {fsrc a}"
  | .fop2 _ op dst a b => do
    let name ← match op with
      | .min => some "v_min_f32" | .max => some "v_max_f32" | .add => some "v_add_f32" | .mul => some "v_mul_f32"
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
  | .f64 _ .add dst a b _ => do some s!"v_add_f64 {vectorPair dst}, {← fsrc64 a}, {← fsrc64 b}"
  | .f64 _ .mul dst a b _ => do some s!"v_mul_f64 {vectorPair dst}, {← fsrc64 a}, {← fsrc64 b}"
  | .f64 _ .fma dst a b c => do some s!"v_fma_f64 {vectorPair dst}, {← fsrc64 a}, {← fsrc64 b}, {← fsrc64 c}"
  | .cvtF32F64 _ false dst a => do some s!"v_cvt_f32_f64 v{dst}, {← fsrc64 a}"
  | .cvtF64F32 _ false dst a => some s!"v_cvt_f64_f32 {vectorPair dst}, {vsrc a}"
  | .vcmpLtF64 dst a b => do some s!"v_cmp_lt_f64 {pair dst}, {← fsrc64 a}, {← fsrc64 b}"
  | .pkSel2 _ .add dst a b => packed "v_pk_add_f32" dst [a, b]
  | .pkSel2 _ .mul dst a b => packed "v_pk_mul_f32" dst [a, b]
  | .pkSelFma _ dst a b c => packed "v_pk_fma_f32" dst [a, b, c]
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
      for element in [Element.f32, .f16, .bf16, .f64] do
        printValue target s!"{operationName op}_{elementName element}{suffix}" (elementCode target op element sat 54 a b c 64 36)
      for element in [Element.f16, .bf16] do
        printValue target s!"{operationName op}_{elementName element}x2{suffix}"
          (packedCode target op element sat 54 a.1 b.1 c.1 64 36)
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
  for signed in [false, true] do
    for (width, bits) in [(ShortWidth.w8, 8), (.w16, 16), (.w32, 32)] do
      for mode in rounds do
        for source in single do
          printValue target s!"integer_{roundName mode}_{elementName source}_{signedName signed}{bits}"
            (toIntegerCode target source mode width signed 54 a 64)
    for result in single do
      printValue target s!"float_{signedName signed}32_{elementName result}" (fromIntegerCode target signed result 54 a 64 36)
    for result in [RegWidth.w16, .w32, .w64] do
      printCode target s!"byte_{signedName signed}8_{result.bits}" (convertByte signed result) 1
  for element in single do
    printValue target s!"div_{elementName element}" (divideCode target element false 54 a b 64 36)
  for element in short do
    printValue target s!"div_{elementName element}x2" (packedDivide target element 54 a b 64 36)
    let halves (name : String) (code : Code) := printValue target name (widenHalves target element 64 a b ++
      (halfPlacement 54 [] a b 64 36).instrs code)
    halves s!"minabs_{elementName element}" smallerHalf
    halves s!"minabs_{elementName element}x2" smallerHalves
  printValue target "minabs_f32" (Placement.instrs { sources := [a, b], predicates := [], dst := 54, masks := [], temp := 64, maskTemp := 36 }
    smallerMagnitude)
  printCode target "minabs_f64" smallerDouble 4
  let pairOperations := operations.map (fun (name, op) => (s!"unary_{name}_f32x2_f32x2", PairOp.unary op)) ++
    [("div_f32x2", .div), ("minabs_f32x2", .smallerMagnitude), ("min_f32x2", .binary .min), ("max_f32x2", .binary .max)]
  for (name, op) in pairOperations do
    printValue target name (pairRow (op.code target 64 36) 54 72 [.vgpr 40, .vgpr 42] [.vgpr 41, .vgpr 43])
  printValue target "packbytes" (packBytes target 54 64 a b)
  printValue target "unpackbytes" (unpackBytes target 54 64 40)
  printCode target "unpackbytes_e5m2" unpackShortFloats 1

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
  printQuads target
  printFloats target
  printConversions target
