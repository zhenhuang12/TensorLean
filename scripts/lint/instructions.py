"""The reviewed statements and device cases of each PTX instruction."""

# The statements of each module `AMDGPU/Lowering/Instr/<name>Spec.lean`.
STATEMENTS = {
    "AsyncCopy": ("AsyncCopyTurnsExpected",),
    "Bulk": ("StoreBulkExpected",),
    "ByteFloat": ("UnpackShortFloatsExpected",),
    "CollectiveRows": (
        "BallotRowExpected",
        "ElectRowExpected",
        "ReduceFloatRowsExpected",
        "ReduceRowsExpected",
        "ShuffleRowExpected",
        "VoteRowExpected",
    ),
    "ControlRows": (
        "GuardLanesExpected",
        "GuardedBranchExpected",
        "TrapExpected",
    ),
    "CopyGroups": ("GroupWaitEncodingExpected",),
    "Diverge": ("DivergeExpected",),
    "DoubleOrder": ("DoublePredicateExpected",),
    "ElementRows": (
        "JoinElementsExpected",
        "PackWordsExpected",
        "RoundBf16Expected",
        "SplitElementsExpected",
    ),
    "FieldRows": (
        "FieldExtractExpected",
        "FieldInsertExpected",
        "PermuteBytesExpected",
    ),
    "FloatRows": (
        "ConvertIntegerExpected",
        "FloatClampExpected",
        "FloatFmaMixExpected",
        "FloatMax3Expected",
        "FloatPackBf16Expected",
        "FloatPredicateExpected",
        "FloatSaturateExpected",
    ),
    "Groups": (
        "BallotGroupsExpected",
        "ElectGroupsExpected",
        "GroupLoopExpected",
        "GroupMembersExpected",
        "ReduceFloatGroupsExpected",
        "ReduceGroupsExpected",
        "ShuffleGroupsExpected",
        "VoteGroupsExpected",
    ),
    "GuardLoop": (
        "GuardedLoopExpected",
        "GuardedTrapExpected",
    ),
    "Half": (
        "CompareHalfExpected",
        "FmaHalfExpected",
        "PackHalfExpected",
    ),
    "HalfOrder": ("HalfPredicateExpected",),
    "IntegerRows": (
        "AddCarryExpected",
        "CountZerosExpected",
        "FindBitExpected",
        "FunnelShiftExpected",
        "HalfSumsExpected",
        "MadLowExpected",
        "MadWideExpected",
        "MulWideExpected",
        "PopulationExpected",
        "PredicateConstantExpected",
        "PredicateExpected",
        "SelectExpected",
        "SetPredicateExpected",
        "ShiftLeftExpected",
        "ShiftRightExpected",
        "TableExpected",
        "UnaryExpected",
    ),
    "Layout": (
        "MatrixLayoutExpected",
        "WarpMmaLayoutExpected",
        "WarpMmaResultExpected",
    ),
    "Max3Rows": (
        "DoubleMax3Expected",
        "HalfMax3Expected",
    ),
    "MemoryRows": (
        "CvtaSharedExpected",
        "LocateExpected",
    ),
    "Move": (
        "BrevExpected",
        "BrevWideExpected",
        "CvtaToSharedExpected",
        "MovExpected",
        "PackExpected",
        "SelpExpected",
        "SelpWideExpected",
        "UnpackExpected",
    ),
    "Narrow": (
        "NarrowCodeExpected",
        "NarrowProductExpected",
        "NarrowValueExpected",
    ),
    "OcpBytes": (
        "PackOcpExpected",
        "UnpackOcpExpected",
    ),
    "PairRows": ("PairPredicateExpected",),
    "Quad": (
        "QuadCarryExpected",
        "QuadMadExpected",
        "QuadPredicateExpected",
        "QuadSelectExpected",
        "QuadSignFreeExpected",
        "QuadUnaryExpected",
    ),
    "QuadBits": (
        "QuadCountExpected",
        "QuadFieldExpected",
        "QuadReverseExpected",
        "QuadShiftExpected",
    ),
    "Registered": (
        "AsyncCopyEverywhereExpected",
        "CopyWordsEverywhereExpected",
        "FillByteEverywhereExpected",
        "GroupWaitEverywhereExpected",
        "GroupedCompleteEverywhereExpected",
        "LoadConvertedEverywhereExpected",
        "LoadMatrixRowEverywhereExpected",
        "LoadNarrowConvertedEverywhereExpected",
        "LoadNarrowEverywhereExpected",
        "LoadParamEverywhereExpected",
        "LoadWordsEverywhereExpected",
        "MatrixLoadEverywhereExpected",
        "MatrixOrderEverywhereExpected",
        "SharedAfterWaitEverywhereExpected",
        "StoreConvertedEverywhereExpected",
        "StoreMatrixRowEverywhereExpected",
        "StoreNarrowEverywhereExpected",
        "StoreWordsEverywhereExpected",
        "WalkReachableEverywhereExpected",
        "WarpSyncEverywhereExpected",
    ),
    "Sites": (
        "SiteBallotExpected",
        "SiteElectExpected",
        "SiteReduceExpected",
        "SiteReduceFloatExpected",
        "SiteShuffleExpected",
        "SiteVoteExpected",
        "SitesExpected",
    ),
    "SpacedMemory": ("PaddedSpacedExpected",),
    "Sync": ("BranchExpected",),
    "Walk": ("LoopExpected",),
    "WarpProduct": ("WarpProductExpected",),
    "WarpProductHalf": ("WarpProductHalfExpected",),
}
STATEMENT_MODULES = {
    statement: f"AMDGPU/Lowering/Instr/{module}Spec.lean"
    for module, statements in STATEMENTS.items()
    for statement in statements
}

COMPARISONS = ("eq", "ge", "gt", "le", "lt", "ne")
FLOAT_COMPARISONS = tuple(
    f"value_setp_{kind}_{relation}_{order}"
    for kind in ("bf16", "bf16x2", "f16", "f16x2", "f32x2", "f64")
    for relation in (*COMPARISONS, "nan", "num")
    for order in ("ordered", "unordered")
)
WIDE_COMPARISONS = tuple(
    f"value_quad_setp_{relation}_{sign}" for relation in COMPARISONS for sign in "su"
)

# PTX instructions: the statements about their AMD sequences, the cases of the report of
# `isa_hardware.py` that run the instructions of these sequences, and the cases of the report
# of `isa_rows.py` that run the whole sequences.
INSTRUCTIONS = {
    "cvtaToGlobal": (("MovExpected",), ("s_vmov",), ()),
    "cvtaParam": (("MovExpected",), ("s_vmov",), ()),
    "cvtaToShared": (("CvtaToSharedExpected",), ("flat_lds",), ()),
    "mov": (
        (
            "MovExpected",
            "PredicateExpected",
            "PredicateConstantExpected",
        ),
        (
            "s_vmov",
            "v_mov_literal",
            "s_and_b64",
            "s_andn2_b64",
            "s_or_b64",
        ),
        (),
    ),
    "pack": (
        (
            "PackExpected",
            "MovExpected",
        ),
        (
            "v_and_b32",
            "v_lshlrev_b32",
            "v_or_b32",
        ),
        (),
    ),
    "unpack": (
        (
            "UnpackExpected",
            "MovExpected",
        ),
        (
            "v_and_b32",
            "v_lshrrev_b32",
        ),
        (),
    ),
    "lop3": (("TableExpected",), ("v_bfi_b32",), ()),
    "prmt": (
        ("PermuteBytesExpected",),
        (
            "v_perm_b32",
            "v_perm_b32_codes",
        ),
        (),
    ),
    "addx2": (
        ("HalfSumsExpected",),
        (
            "v_pk_add_u16",
            "v_pk_sub_u16",
        ),
        (),
    ),
    "shf": (
        ("FunnelShiftExpected",),
        (
            "v_alignbit_b32",
            "v_alignbit_b32_small",
        ),
        (),
    ),
    "pbin": (
        ("PredicateExpected",),
        (
            "s_and_b64",
            "s_or_b64",
            "s_xor_b64",
            "s_andn2_b64",
        ),
        (),
    ),
    "pnot": (
        ("PredicateExpected",),
        (
            "s_xor_b64",
            "s_andn2_b64",
        ),
        (),
    ),
    "ld": (
        (
            "LocateExpected",
            "LoadWordsEverywhereExpected",
            "LoadNarrowEverywhereExpected",
            "LoadParamEverywhereExpected",
            "LoadConvertedEverywhereExpected",
            "LoadNarrowConvertedEverywhereExpected",
            "ConvertIntegerExpected",
        ),
        (
            "global_pair",
            "global_negative_offset",
            "buffer_dword",
            "buffer_x2",
            "buffer_x4",
            "ds_b64",
            "ds_b128",
            "s_load",
            "ds_read_u8",
            "ds_read_i8",
            "ds_read_u16",
            "ds_read_i16",
            "buffer_load_ubyte",
            "buffer_load_sbyte",
            "buffer_load_ushort",
            "buffer_load_sshort",
            "flat_global",
            "flat_lds",
        ),
        (),
    ),
    "ldv": (
        (
            "LoadWordsEverywhereExpected",
            "LoadConvertedEverywhereExpected",
            "LoadNarrowConvertedEverywhereExpected",
            "SplitElementsExpected",
        ),
        (
            "buffer_x2",
            "buffer_x4",
            "ds_b64",
            "ds_b128",
            "v_bfe_u32",
            "v_bfe_i32",
        ),
        (),
    ),
    "st": (
        (
            "LocateExpected",
            "StoreWordsEverywhereExpected",
            "StoreNarrowEverywhereExpected",
            "StoreConvertedEverywhereExpected",
        ),
        (
            "buffer_dword",
            "buffer_x2",
            "buffer_x4",
            "ds_b64",
            "ds_b128",
            "ds_write_b8",
            "ds_write_b16",
            "global_store_byte",
            "global_store_short",
            "global_pair",
        ),
        (),
    ),
    "stv": (
        (
            "JoinElementsExpected",
            "StoreConvertedEverywhereExpected",
            "StoreWordsEverywhereExpected",
        ),
        (
            "buffer_x2",
            "buffer_x4",
            "ds_b64",
            "ds_b128",
            "v_lshl_or_b32",
        ),
        (),
    ),
    "stBulk": (
        ("StoreBulkExpected",),
        (),
        (
            "st_bulk_8",
            "st_bulk_16",
            "st_bulk_32",
        ),
    ),
    "cvtaShared": (
        ("CvtaSharedExpected",),
        (
            "flat_lds",
            "src_shared_base",
        ),
        (),
    ),
    "selp": (
        (
            "SelectExpected",
            "SelpExpected",
            "SelpWideExpected",
            "QuadSelectExpected",
        ),
        (
            "v_cmp_gt_i32",
            "v_cmp_eq_u32",
        ),
        ("value_quad_selp",),
    ),
    "brev": (
        (
            "BrevExpected",
            "BrevWideExpected",
            "QuadReverseExpected",
        ),
        (
            "v_bfrev",
            "brev_b64",
        ),
        ("value_quad_brev",),
    ),
    "iun": (
        (
            "UnaryExpected",
            "NarrowCodeExpected",
            "NarrowValueExpected",
            "QuadUnaryExpected",
        ),
        (
            "v_not_b32",
            "v_sub_u32",
            "v_max_i32",
            "v_subb_co_u32",
            "v_bfe_u32",
            "v_bfe_i32",
        ),
        (
            "value_quad_neg",
            "value_quad_abs_s",
            "value_quad_abs_u",
        ),
    ),
    "shl": (
        (
            "ShiftLeftExpected",
            "NarrowCodeExpected",
            "NarrowValueExpected",
            "QuadShiftExpected",
        ),
        (
            "v_lshlrev_b32",
            "v_lshlrev_b64",
            "v_lshlrev_b64_small",
            "v_cmp_lt_u32",
            "v_bfe_u32",
            "v_bfe_i32",
        ),
        ("value_quad_shl",),
    ),
    "shr": (
        (
            "ShiftRightExpected",
            "NarrowCodeExpected",
            "NarrowValueExpected",
            "QuadShiftExpected",
        ),
        (
            "v_lshrrev_b32",
            "v_ashrrev_i32",
            "v_lshrrev_b64",
            "v_ashrrev_i64",
            "v_min_u32",
            "v_bfe_u32",
            "v_bfe_i32",
            "narrow_arithmetic_u8",
            "narrow_arithmetic_i8",
        ),
        (
            "value_quad_shr_s",
            "value_quad_shr_u",
        ),
    ),
    "bfe": (
        (
            "FieldExtractExpected",
            "NarrowCodeExpected",
            "NarrowValueExpected",
            "QuadFieldExpected",
        ),
        (
            "v_lshrrev_b64",
            "v_ashrrev_i64",
            "v_lshlrev_b64",
            "v_min_u32",
            "v_sub_u32",
            "v_bfe_u32",
            "v_bfe_i32",
        ),
        (
            "value_quad_bfe_s",
            "value_quad_bfe_u",
        ),
    ),
    "bfi": (
        (
            "FieldInsertExpected",
            "QuadFieldExpected",
        ),
        (
            "v_bfi_b32",
            "v_lshrrev_b32",
            "v_lshlrev_b32",
            "v_lshrrev_b64",
            "v_lshlrev_b64",
        ),
        ("value_quad_bfi",),
    ),
    "popc": (
        (
            "PopulationExpected",
            "NarrowCodeExpected",
            "NarrowValueExpected",
            "QuadCountExpected",
        ),
        (
            "v_bcnt_u32_b32",
            "v_bfe_u32",
            "v_bfe_i32",
        ),
        ("value_quad_popc",),
    ),
    "clz": (
        (
            "CountZerosExpected",
            "QuadCountExpected",
        ),
        (
            "v_ffbh_u32",
            "v_ffbh_u32_small",
            "v_min_u32",
        ),
        ("value_quad_clz",),
    ),
    "bfind": (
        (
            "FindBitExpected",
            "QuadCountExpected",
        ),
        (
            "v_ffbh_u32",
            "v_ashrrev_i32",
            "v_xor_b32",
        ),
        (
            "value_quad_bfind_s",
            "value_quad_bfind_u",
            "value_quad_shiftamt_s",
            "value_quad_shiftamt_u",
        ),
    ),
    "mulWide": (
        (
            "MulWideExpected",
            "NarrowCodeExpected",
            "NarrowProductExpected",
            "QuadSignFreeExpected",
        ),
        (
            "v_mul_lo_u32",
            "v_mul_hi_u32",
            "v_mul_hi_i32",
            "v_bfe_u32",
            "v_bfe_i32",
            "narrow_arithmetic_u8",
            "narrow_arithmetic_i8",
        ),
        ("value_quad_mullo",),
    ),
    "madLo": (
        (
            "MadLowExpected",
            "NarrowCodeExpected",
            "NarrowValueExpected",
            "QuadMadExpected",
        ),
        (
            "v_mul_lo_u32",
            "v_mul_hi_u32",
            "v_add3_u32",
            "v_addc_co_u32",
        ),
        ("value_quad_mad",),
    ),
    "madWide": (
        (
            "MadWideExpected",
            "NarrowCodeExpected",
            "NarrowProductExpected",
            "QuadMadExpected",
        ),
        (
            "v_mul_lo_u32",
            "v_mul_hi_u32",
            "v_mul_hi_i32",
            "v_addc_co_u32",
            "v_bfe_u32",
            "v_bfe_i32",
        ),
        ("value_quad_mad",),
    ),
    "addc": (
        (
            "AddCarryExpected",
            "QuadCarryExpected",
        ),
        (
            "v_add_co_u32_exec",
            "v_addc_co_u32",
            "v_subb_co_u32",
        ),
        (
            "value_quad_carry_add",
            "value_quad_carry_sub",
        ),
    ),
    "setp": (
        (
            "SetPredicateExpected",
            "NarrowCodeExpected",
            "NarrowValueExpected",
            "QuadPredicateExpected",
        ),
        (
            "v_cmp_lt_i32",
            "v_cmp_eq_i32",
            "v_cmp_le_i32",
            "v_cmp_gt_i32",
            "v_cmp_ne_i32",
            "v_cmp_ge_i32",
            "v_cmp_lt_u32",
            "v_cmp_eq_u32",
            "v_cmp_le_u32",
            "v_cmp_gt_u32",
            "v_cmp_ne_u32",
            "v_cmp_ge_u32",
            "v_bfe_u32",
            "v_bfe_i32",
            "narrow_arithmetic_u8",
            "narrow_arithmetic_i8",
        ),
        WIDE_COMPARISONS,
    ),
    "fsetp": (
        (
            "FloatPredicateExpected",
            "CompareHalfExpected",
            "HalfPredicateExpected",
            "DoublePredicateExpected",
            "PairPredicateExpected",
        ),
        (
            "v_cmp_gt_f32",
            "v_cmp_eq_f32",
            "v_cmp_o_f32",
            "v_cmp_u_f32",
            "v_cvt_f32_f16",
        ),
        FLOAT_COMPARISONS,
    ),
    "ffmaMix": (
        (
            "FloatFmaMixExpected",
            "FmaHalfExpected",
            "FloatClampExpected",
            "FloatSaturateExpected",
        ),
        (
            "v_lshlrev_b32",
            "v_cvt_f32_f16",
            "v_fma_f32",
        ),
        (),
    ),
    "fmax3": (
        (
            "FloatMax3Expected",
            "DoubleMax3Expected",
            "HalfMax3Expected",
        ),
        ("v_max3_f32",),
        (
            "value_max3_f64",
            "value_max3_f16x2",
            "value_max3_bf16x2",
        ),
    ),
    "cvtPack": (
        (
            "RoundBf16Expected",
            "PackHalfExpected",
            "PackWordsExpected",
        ),
        (
            "round_bf16_integer",
            "v_add3_u32",
            "v_lshrrev_b32",
            "v_lshl_or_b32",
            "v_cmp_u_f32",
            "v_cvt_f16_f32",
        ),
        (),
    ),
    "cvtFromF8x2": (
        (
            "UnpackOcpExpected",
            "UnpackShortFloatsExpected",
        ),
        (),
        (
            "value_ocpunpack_e4m3",
            "value_unpackbytes_e5m2",
        ),
    ),
    "cvtToF8x2": (
        ("PackOcpExpected",),
        (),
        (
            "value_ocppack_e4m3",
            "value_ocppack_e5m2",
        ),
    ),
    "warpSync": (
        (
            "WarpSyncEverywhereExpected",
            "GroupMembersExpected",
            "SitesExpected",
            "DivergeExpected",
        ),
        (),
        ("wave_warp_sync",),
    ),
    "shfl": (
        (
            "ShuffleRowExpected",
            "ShuffleGroupsExpected",
            "GroupLoopExpected",
            "SiteShuffleExpected",
        ),
        (),
        (
            "shfl_up",
            "shfl_down",
            "shfl_bfly",
            "shfl_idx",
            "site_shfl_up",
            "site_shfl_down",
            "site_shfl_bfly",
            "site_shfl_idx",
        ),
    ),
    "elect": (
        (
            "ElectRowExpected",
            "ElectGroupsExpected",
            "GroupLoopExpected",
            "SiteElectExpected",
        ),
        (),
        (
            "elect",
            "site_elect",
        ),
    ),
    "vote": (
        (
            "VoteRowExpected",
            "VoteGroupsExpected",
            "GroupLoopExpected",
            "SiteVoteExpected",
        ),
        (),
        (
            "vote_all",
            "vote_any",
            "vote_uni",
            "site_vote_all",
            "site_vote_any",
            "site_vote_uni",
        ),
    ),
    "ballot": (
        (
            "BallotRowExpected",
            "BallotGroupsExpected",
            "GroupLoopExpected",
            "SiteBallotExpected",
        ),
        (),
        (
            "ballot",
            "site_ballot",
        ),
    ),
    "redux": (
        (
            "ReduceRowsExpected",
            "ReduceFloatRowsExpected",
            "ReduceGroupsExpected",
            "GroupLoopExpected",
            "ReduceFloatGroupsExpected",
            "SiteReduceExpected",
            "SiteReduceFloatExpected",
        ),
        (),
        (
            "redux_add",
            "redux_and",
            "redux_f32_max",
            "redux_f32_max_abs",
            "redux_f32_min",
            "redux_f32_min_abs",
            "redux_max_s32",
            "redux_max_u32",
            "redux_min_s32",
            "redux_min_u32",
            "redux_or",
            "redux_xor",
            "site_redux_add",
            "site_redux_and",
            "site_redux_f32_max",
            "site_redux_f32_max_abs",
            "site_redux_f32_min",
            "site_redux_f32_min_abs",
            "site_redux_max_s32",
            "site_redux_max_u32",
            "site_redux_min_s32",
            "site_redux_min_u32",
            "site_redux_or",
            "site_redux_xor",
        ),
    ),
    "trap": (
        (
            "TrapExpected",
            "GuardedTrapExpected",
        ),
        (),
        ("guarded_trap",),
    ),
    "bra": (
        (
            "BranchExpected",
            "GuardedBranchExpected",
            "GuardLanesExpected",
            "DivergeExpected",
            "LoopExpected",
            "WalkReachableEverywhereExpected",
            "GuardedLoopExpected",
        ),
        (
            "s_cbranch_scc0",
            "s_cbranch_scc1",
            "s_cbranch_vccz",
            "s_cbranch_vccnz",
            "s_cbranch_execz",
            "s_cbranch_execnz",
            "s_cbranch_loop",
        ),
        ("guarded_loop",),
    ),
    "cpAsync": (
        (
            "CopyWordsEverywhereExpected",
            "FillByteEverywhereExpected",
            "AsyncCopyEverywhereExpected",
            "AsyncCopyTurnsExpected",
        ),
        (
            "copy_or_zero_byte",
            "ds_write_b8",
        ),
        (
            "cp_async_4",
            "cp_async_8",
            "cp_async_16",
        ),
    ),
    "cpAsyncCommit": (
        (
            "GroupedCompleteEverywhereExpected",
            "GroupWaitEverywhereExpected",
        ),
        (),
        ("group_wait",),
    ),
    "cpAsyncWait": (
        (
            "GroupWaitEverywhereExpected",
            "GroupWaitEncodingExpected",
            "SharedAfterWaitEverywhereExpected",
        ),
        (),
        ("group_wait",),
    ),
    "cpAsyncWaitAll": (
        (
            "GroupWaitEverywhereExpected",
            "SharedAfterWaitEverywhereExpected",
        ),
        (),
        ("group_wait",),
    ),
    "bulkCommit": (
        (
            "GroupedCompleteEverywhereExpected",
            "GroupWaitEverywhereExpected",
        ),
        (),
        ("group_wait",),
    ),
    "bulkWait": (
        (
            "GroupWaitEverywhereExpected",
            "GroupWaitEncodingExpected",
            "SharedAfterWaitEverywhereExpected",
        ),
        (),
        ("group_wait",),
    ),
    "ldmatrix": (
        (
            "MatrixLayoutExpected",
            "MatrixLoadEverywhereExpected",
            "ShuffleRowExpected",
            "LoadNarrowEverywhereExpected",
            "LoadMatrixRowEverywhereExpected",
        ),
        (
            "ds_b64",
            "ds_b128",
        ),
        (
            "wave_ldmatrix_x1",
            "wave_ldmatrix_x2",
            "wave_ldmatrix_x4",
            "wave_ldmatrix_x1_trans",
            "wave_ldmatrix_x2_trans",
            "wave_ldmatrix_x4_trans",
        ),
    ),
    "stmatrix": (
        (
            "MatrixLayoutExpected",
            "ShuffleRowExpected",
            "StoreWordsEverywhereExpected",
            "StoreNarrowEverywhereExpected",
            "StoreMatrixRowEverywhereExpected",
        ),
        (
            "ds_b64",
            "ds_b128",
        ),
        (
            "wave_stmatrix_x1",
            "wave_stmatrix_x2",
            "wave_stmatrix_x4",
            "wave_stmatrix_x1_trans",
            "wave_stmatrix_x2_trans",
            "wave_stmatrix_x4_trans",
        ),
    ),
    "mmaSync": (
        (
            "WarpMmaLayoutExpected",
            "WarpMmaResultExpected",
            "WarpProductExpected",
            "WarpProductHalfExpected",
        ),
        (),
        (
            "wave_mma_k16_f16",
            "wave_mma_k16_f16_half",
            "wave_mma_k16_bf16",
            "wave_mma_k8_f16",
            "wave_mma_k8_f16_half",
            "wave_mma_k8_bf16",
            "wave_mma_k8wide_f32",
        ),
    ),
    "wgmmaFence": (
        (
            "MatrixOrderEverywhereExpected",
            "PaddedSpacedExpected",
        ),
        (
            "copy_after_mfma",
            "v_mfma_16x16x16_overlap_factors",
            "v_mfma_16x16x16_overlap_addend",
            "v_mfma_16x16x16_overlap_same",
        ),
        (),
    ),
    "wgmmaCommit": (
        (
            "MatrixOrderEverywhereExpected",
            "PaddedSpacedExpected",
        ),
        (
            "copy_after_mfma",
            "v_mfma_16x16x16_overlap_factors",
            "v_mfma_16x16x16_overlap_addend",
            "v_mfma_16x16x16_overlap_same",
        ),
        (),
    ),
    "wgmmaWait": (
        (
            "MatrixOrderEverywhereExpected",
            "PaddedSpacedExpected",
        ),
        (
            "copy_after_mfma",
            "v_mfma_16x16x16_overlap_factors",
            "v_mfma_16x16x16_overlap_addend",
            "v_mfma_16x16x16_overlap_same",
        ),
        (),
    ),
}

# Additions for instructions that only one target has.
TARGET_INSTRUCTIONS = {
    ("gfx950", "cvtPack"): (("FloatPackBf16Expected",), ("v_cvt_pk_bf16",), ()),
}
