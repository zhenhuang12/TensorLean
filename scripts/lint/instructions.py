"""The reviewed statements and device cases of each PTX instruction."""

from itertools import product

# The statements of each module `AMDGPU/Lowering/Instr/<name>Spec.lean`.
STATEMENTS = {
    "AsyncCopy": ("AsyncCopyTurnsExpected",),
    "Bulk": ("StoreBulkExpected",),
    "ByteFloat": ("UnpackShortFloatsExpected",),
    "ClusterRows": (
        "ClusterRankExpected",
        "ClusterRegisterExpected",
    ),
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
        "SpecialRegisterExpected",
        "TrapExpected",
    ),
    "ConvertFloat": (
        "ConvertFloatExpected",
        "ConvertToDoubleExpected",
    ),
    "ConvertOnce": (
        "DoubleToShortExpected",
        "ElementToWideExpected",
        "FromDoubleExpected",
        "FromShortExpected",
        "FromWideExpected",
    ),
    "ConvertSat": ("ConvertSatExpected",),
    "CopyGroups": ("GroupWaitEncodingExpected",),
    "Diverge": (
        "DivergeExpected",
        "EndLanesExpected",
    ),
    "Divide": ("DivideExpected",),
    "Double": ("DoubleConvertExpected",),
    "DoubleIntegers": (
        "DoubleIntegralExpected",
        "DoubleToPairExpected",
        "DoubleToWordExpected",
        "PairToDoubleExpected",
        "WordToDoubleExpected",
    ),
    "DoubleOrder": ("DoublePredicateExpected",),
    "ElementArithmetic": (
        "ElementArithmeticExpected",
        "PairArithmeticExpected",
    ),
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
        "FloatFmaExpected",
        "FloatFmaMixExpected",
        "FloatIntegralExpected",
        "FloatMax3Expected",
        "FloatPackBf16Expected",
        "FloatPredicateExpected",
        "FloatSaturateExpected",
        "FloatToIntegerExpected",
        "FloatWidenBf16Expected",
        "IntegerToFloatExpected",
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
        "NarrowHalfExpected",
        "PackHalfExpected",
        "WidenHalfExpected",
    ),
    "HalfOrder": ("HalfPredicateExpected",),
    "IntegerRows": (
        "AddCarryExpected",
        "BinaryExpected",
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
    "LaunchRows": ("GridNumberExpected",),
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
        "NarrowBinaryExpected",
        "NarrowCodeExpected",
        "NarrowProductExpected",
        "NarrowValueExpected",
    ),
    "OcpBytes": (
        "PackOcpExpected",
        "UnpackOcpExpected",
    ),
    "OnceRows": (
        "OnceRowExpected",
        "PackedOnceExpected",
    ),
    "PairRows": ("PairPredicateExpected",),
    "Quad": (
        "QuadCarryExpected",
        "QuadChoiceExpected",
        "QuadMadExpected",
        "QuadPlainExpected",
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
    "QuadFloat": (
        "FromQuadExpected",
        "ToQuadExpected",
    ),
    "QuadHigh": ("QuadHighExpected",),
    "Registered": (
        "AsyncCopyEverywhereExpected",
        "ClusterCountEverywhereExpected",
        "CopyWordsEverywhereExpected",
        "ExtentRegisterEverywhereExpected",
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
        "ReturnEverywhereExpected",
        "SharedAfterWaitEverywhereExpected",
        "StoreConvertedEverywhereExpected",
        "StoreMatrixRowEverywhereExpected",
        "StoreNarrowEverywhereExpected",
        "StoreWordsEverywhereExpected",
        "WalkReachableEverywhereExpected",
        "WarpSyncEverywhereExpected",
    ),
    "RoundOnce": ("NarrowOnceExpected",),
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
    "UnaryRows": (
        "ConvertByteExpected",
        "PackedUnaryExpected",
        "ToIntegerExpected",
        "UnaryElementExpected",
    ),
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


def conversion_cases(kind, *parts):
    """Names of the device cases of one conversion sequence for every choice of its formats."""
    return tuple("_".join(("value", kind, *choice)) for choice in product(*parts))


ROUNDINGS = ("rmi", "rni", "rpi", "rzi")
SINGLE_FLOATS = ("bf16", "f16", "f32")
FLOATS = (*SINGLE_FLOATS, "f64")
SHORT_INTEGERS = ("s8", "s16", "s32", "u8", "u16", "u32")
WIDE_INTEGERS = ("s64", "s128", "u64", "u128")
INTEGERS = (*SHORT_INTEGERS, *WIDE_INTEGERS)
CONVERSIONS = (
    *conversion_cases("byte", ("s8", "u8"), ("16", "32", "64")),
    *conversion_cases("integer", ROUNDINGS, SINGLE_FLOATS, SHORT_INTEGERS),
    *conversion_cases("clamp", ROUNDINGS, SINGLE_FLOATS, WIDE_INTEGERS),
    *conversion_cases("clamp", ROUNDINGS, ("f64",), INTEGERS),
    *conversion_cases("sat", INTEGERS, FLOATS),
    *conversion_cases("once", ("f64", *INTEGERS), SINGLE_FLOATS),
    *conversion_cases("once", ("s32", "u32", *WIDE_INTEGERS), ("f64",)),
    *conversion_cases("integral", ROUNDINGS, ("f64",)),
    *conversion_cases("unary", ("copy", *ROUNDINGS), SINGLE_FLOATS, SINGLE_FLOATS),
    *conversion_cases(
        "unary", ("copy", *ROUNDINGS), ("bf16x2", "f16x2"), ("bf16x2", "f16x2")
    ),
    *conversion_cases("unary", ("copy", *ROUNDINGS), ("f32x2",), ("f32x2",)),
)

# PTX instructions: the statements about their AMD sequences, the cases of the report of
# `isa_hardware.py` that run the instructions of these sequences, and the cases of the report
# of `isa_rows.py` that run the whole sequences.
INSTRUCTIONS = {
    "movSReg64": (("GridNumberExpected",), ("dispatch_id",), ()),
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
    "ibin": (
        (
            "BinaryExpected",
            "DivideExpected",
            "NarrowCodeExpected",
            "NarrowValueExpected",
            "NarrowBinaryExpected",
            "QuadPlainExpected",
            "QuadSignFreeExpected",
            "QuadChoiceExpected",
            "QuadHighExpected",
        ),
        (
            "divide_s128",
            "divide_s16",
            "divide_s32",
            "divide_s64",
            "divide_s8",
            "divide_u128",
            "divide_u16",
            "divide_u32",
            "divide_u64",
            "divide_u8",
            "narrow_arithmetic_i8",
            "narrow_arithmetic_u8",
            "v_add_u32",
            "v_addc_co_u32",
            "v_and_b32",
            "v_max_i32",
            "v_max_u32",
            "v_min_i32",
            "v_min_u32",
            "v_mul_hi_i32",
            "v_mul_hi_u32",
            "v_mul_lo_u32",
            "v_or_b32",
            "v_sub_u32",
            "v_subb_co_u32",
            "v_xor_b32",
        ),
        (
            "value_narrow_add_s16",
            "value_narrow_add_s8",
            "value_narrow_add_u16",
            "value_narrow_add_u8",
            "value_narrow_and_s16",
            "value_narrow_and_s8",
            "value_narrow_and_u16",
            "value_narrow_and_u8",
            "value_narrow_max_s16",
            "value_narrow_max_s8",
            "value_narrow_max_u16",
            "value_narrow_max_u8",
            "value_narrow_maxrelu_s16",
            "value_narrow_maxrelu_s8",
            "value_narrow_maxrelu_u16",
            "value_narrow_maxrelu_u8",
            "value_narrow_min_s16",
            "value_narrow_min_s8",
            "value_narrow_min_u16",
            "value_narrow_min_u8",
            "value_narrow_mulhi_s16",
            "value_narrow_mulhi_s8",
            "value_narrow_mulhi_u16",
            "value_narrow_mulhi_u8",
            "value_narrow_mullo_s16",
            "value_narrow_mullo_s8",
            "value_narrow_mullo_u16",
            "value_narrow_mullo_u8",
            "value_narrow_or_s16",
            "value_narrow_or_s8",
            "value_narrow_or_u16",
            "value_narrow_or_u8",
            "value_narrow_sub_s16",
            "value_narrow_sub_s8",
            "value_narrow_sub_u16",
            "value_narrow_sub_u8",
            "value_narrow_xor_s16",
            "value_narrow_xor_s8",
            "value_narrow_xor_u16",
            "value_narrow_xor_u8",
            "value_quad_add",
            "value_quad_max_s",
            "value_quad_max_u",
            "value_quad_maxrelu_s",
            "value_quad_maxrelu_u",
            "value_quad_min_s",
            "value_quad_min_u",
            "value_quad_mulhi_s",
            "value_quad_mulhi_u",
            "value_quad_mullo",
            "value_quad_sub",
        ),
    ),
}

# Additions for instructions that only one target has.
# The classes of `docs/amdgpu/differences` that the contract of a row lists. `required.py` has them a second time, and
# `differences.py` compares both with the pages.
INSTRUCTION_DIFFERENCES = {
    "cvt": ("exact-values",),
    "cvtFromF8x2": ("exact-values",),
    "cvtPack": ("exact-values",),
    "cvtToF8x2": ("exact-values",),
    "fbin": ("exact-values",),
    "ffma": ("exact-values",),
    "ffmaMix": ("exact-values",),
    "fmax3": ("exact-values",),
    "fsetp": ("exact-values",),
    "redux": ("exact-values",),
    "wgmma": ("exact-values",),
}

TARGET_INSTRUCTIONS = {
    ("gfx950", "cvtPack"): (("FloatPackBf16Expected",), ("v_cvt_pk_bf16",), ()),
}
