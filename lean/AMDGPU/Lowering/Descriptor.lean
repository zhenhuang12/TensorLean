import AMDGPU.Lowering.Launch

/-!
The launch ABI of a kernel from its descriptor (LLVM AMDGPUUsage, "Kernel Descriptor"), given as
sixteen little-endian words. What the descriptor does not hold is passed separately: the kernarg
alignment of the metadata and the group segment of the dispatch packet.
-/

namespace AMDGPU.Lowering.Abi

def require (condition : Bool) (message : String) : Except String Unit :=
  if condition then .ok () else .error message

/-- Bits `low` to `low + width - 1`. -/
def field (word low width : Nat) : Nat := word >>> low % 2 ^ width

/-- Only descriptors are accepted that enable the kernarg pointer as the one user SGPR besides
preloaded arguments, all three workgroup ids and one work-item id, and a mode that
`Decode.codeInMode` covers. The result holds that mode. A private segment needs `ENABLE_PRIVATE_SEGMENT`,
which adds no SGPR on targets with architected flat scratch. The error names the field. -/
def ofDescriptor (descriptor : List Nat) (kernargAlign ldsBytes : Nat) : Except String Abi :=
  match descriptor with
  | [group, private_, kernarg, 0, _, _, 0, 0, 0, 0, 0, rsrc3, rsrc1, rsrc2, properties, 0] => do
    require (group ≤ ldsBytes) "GROUP_SEGMENT_FIXED_SIZE exceeds the dispatch packet's"
    require (field rsrc3 16 1 == 0) "TG_SPLIT forbids LDS and barriers"
    require (field rsrc1 12 4 == 0) "FLOAT_ROUND_MODE"
    require (field rsrc1 16 2 == 0 || field rsrc1 16 2 == 3) "FLOAT_DENORM_MODE_32"
    require (field rsrc1 18 2 == 3) "FLOAT_DENORM_MODE_16_64"
    require (field rsrc1 26 1 == 0) "FP16_OVFL"
    require (field properties 0 16 == 8) "user SGPRs other than the kernarg pointer"
    let count := field properties 16 7
    require (field rsrc2 1 5 == 2 + count) "USER_SGPR_COUNT"
    require ((field rsrc2 0 1 == 1) == decide (0 < private_)) "ENABLE_PRIVATE_SEGMENT"
    require (field rsrc2 7 3 == 7) "ENABLE_SGPR_WORKGROUP_ID"
    require (field rsrc2 11 2 == 0) "ENABLE_VGPR_WORKITEM_ID"
    return {
      userSgprCount := 2 + count
      privateBytes := private_
      preloadLength := count
      preloadOffset := field properties 23 9
      kernargBytes := kernarg
      kernargAlign
      ldsBytes
      mode := .ofDescriptor rsrc1 }
  | _ => .error "reserved descriptor words"

end AMDGPU.Lowering.Abi
