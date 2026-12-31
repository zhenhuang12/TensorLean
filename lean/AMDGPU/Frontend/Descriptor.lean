import AMDGPU.Frontend.Elf

/-!
The 64-byte kernel descriptor (LLVM AMDGPU usage, "Code Object V3 Kernel Descriptor" and the
`compute_pgm_rsrc` tables for GFX90A and GFX942, which cover both targets). Reserved bits and fields
that must be zero are checked. Modes the machine semantics do not describe are rejected as well: other
rounding or denormal modes, IEEE mode off, clamped fp16 overflow, traps and `TG_SPLIT`.
-/

namespace AMDGPU.Frontend

structure Descriptor where
  groupBytes : Nat
  privateBytes : Nat
  kernargBytes : Nat
  /-- from the descriptor to the kernel's first instruction, in bytes -/
  entryOffset : Int
  /-- first accumulation register in the unified register file. The kernel may use as many VGPRs. -/
  accumOffset : Nat
  /-- allocated vector registers, ordinary and accumulation -/
  vgprs : Nat
  /-- Scalar registers the kernel may use. The field counts blocks of 8, less one. The documented
  formula for GFX9 yields even values only, but the compiler also emits odd ones, as in the captured
  gfx942 `bwd_kernel_fused_noncausal`. The hardware may allocate more. -/
  sgprs : Nat
  dx10Clamp : Bool
  usesScratch : Bool
  userSgprs : Nat
  groupIdX : Bool
  groupIdY : Bool
  groupIdZ : Bool
  /-- 0 initializes the work-item id x, 1 also y, 2 also z -/
  workItemDims : Nat
  dispatchPtr : Bool
  queuePtr : Bool
  kernargPtr : Bool
  dispatchId : Bool
  privateSizeSgpr : Bool
  dynamicStack : Bool
  /-- kernel argument words the firmware may preload, and the first of them -/
  preloadWords : Nat
  preloadOffset : Nat
  deriving DecidableEq, Repr

namespace Descriptor

/-- User SGPRs taken by the enabled fields. -/
def requestedSgprs (d : Descriptor) : Nat :=
  2 * (d.dispatchPtr.toNat + d.queuePtr.toNat + d.kernargPtr.toNat + d.dispatchId.toNat) +
    d.privateSizeSgpr.toNat + d.preloadWords

/-- Read the descriptor whose 64 bytes are `bits` and which starts at byte `start` of the file. -/
def decode (start bits : Nat) : Result Descriptor := do
  let field (low width : Nat) : Nat := bits >>> low % 2 ^ width
  let flag (low : Nat) : Bool := field low 1 == 1
  let expect (low width value : Nat) (name : String) : Result Unit :=
    require (field low width == value)
      s!"byte {start + low / 8}: descriptor field {name} is {field low width}, expected {value}"
  expect 96 32 0 "reserved"
  expect 192 160 0 "reserved"
  -- COMPUTE_PGM_RSRC3
  expect (352 + 6) 10 0 "reserved"
  expect (352 + 16) 1 0 "TG_SPLIT"
  expect (352 + 17) 15 0 "reserved"
  -- COMPUTE_PGM_RSRC1
  expect (384 + 10) 2 0 "PRIORITY"
  expect (384 + 12) 2 0 "FLOAT_ROUND_MODE_32"
  expect (384 + 14) 2 0 "FLOAT_ROUND_MODE_16_64"
  expect (384 + 16) 2 3 "FLOAT_DENORM_MODE_32"
  expect (384 + 18) 2 3 "FLOAT_DENORM_MODE_16_64"
  expect (384 + 20) 1 0 "PRIV"
  expect (384 + 22) 1 0 "DEBUG_MODE"
  expect (384 + 23) 1 1 "ENABLE_IEEE_MODE"
  expect (384 + 24) 1 0 "BULKY"
  expect (384 + 25) 1 0 "CDBG_USER"
  expect (384 + 26) 1 0 "FP16_OVFL"
  expect (384 + 27) 5 0 "reserved"
  -- COMPUTE_PGM_RSRC2
  expect (416 + 6) 1 0 "ENABLE_TRAP_HANDLER"
  expect (416 + 10) 1 0 "ENABLE_SGPR_WORKGROUP_INFO"
  require (field (416 + 11) 2 ≤ 2) s!"byte {start + 53}: descriptor field ENABLE_VGPR_WORKITEM_ID is 3"
  expect (416 + 13) 2 0 "ENABLE_EXCEPTION"
  expect (416 + 15) 9 0 "GRANULATED_LDS_SIZE"
  expect (416 + 24) 8 0 "ENABLE_EXCEPTION"
  -- kernel code properties
  expect 448 1 0 "ENABLE_SGPR_PRIVATE_SEGMENT_BUFFER"
  expect 453 1 0 "ENABLE_SGPR_FLAT_SCRATCH_INIT"
  expect 455 3 0 "reserved"
  expect 458 1 0 "ENABLE_WAVEFRONT_SIZE32"
  expect 460 4 0 "reserved"
  expect 480 32 0 "reserved"
  let entry := field 128 64
  let result : Descriptor :=
    { groupBytes := field 0 32, privateBytes := field 32 32, kernargBytes := field 64 32
      entryOffset := if entry < 2 ^ 63 then entry else (entry : Int) - 2 ^ 64
      accumOffset := 4 * (field 352 6 + 1), vgprs := 8 * (field 384 6 + 1)
      sgprs := 8 * (field (384 + 6) 4 + 1), dx10Clamp := flag (384 + 21)
      usesScratch := flag 416, userSgprs := field 417 5, groupIdX := flag (416 + 7)
      groupIdY := flag (416 + 8), groupIdZ := flag (416 + 9), workItemDims := field (416 + 11) 2
      dispatchPtr := flag 449, queuePtr := flag 450, kernargPtr := flag 451, dispatchId := flag 452
      privateSizeSgpr := flag 454, dynamicStack := flag 459, preloadWords := field 464 7
      preloadOffset := field 471 9 }
  require (result.userSgprs == result.requestedSgprs && result.userSgprs ≤ 16)
    s!"byte {start + 52}: USER_SGPR_COUNT is {result.userSgprs}, the enabled fields take {result.requestedSgprs}"
  require (result.preloadWords == 0 || result.kernargPtr)
    s!"byte {start + 58}: preloaded arguments without a kernarg pointer"
  require (4 * (result.preloadOffset + result.preloadWords) ≤ result.kernargBytes)
    s!"byte {start + 58}: preloaded arguments past the end of the kernarg segment"
  require (result.accumOffset ≤ result.vgprs)
    s!"byte {start + 44}: ACCUM_OFFSET {result.accumOffset} exceeds the {result.vgprs} allocated VGPRs"
  require (result.privateBytes == 0 || result.usesScratch)
    s!"byte {start + 52}: private segment without ENABLE_PRIVATE_SEGMENT"
  return result

end Descriptor

end AMDGPU.Frontend
