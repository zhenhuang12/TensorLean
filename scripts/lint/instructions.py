"""The reviewed statements and device cases of each PTX instruction."""

from itertools import product

# The statements of each module `AMDGPU/Lowering/Instr/<name>Spec.lean`.
STATEMENTS = {
    "ExactValue": ("ExactValueExpected",),
    "Ideal": (
        "IdealDoubleExpected",
        "IdealMixedExpected",
        "IdealPackedExpected",
        "IdealPairExpected",
        "IdealShortExpected",
        "IdealWordExpected",
        "RoundedHeldExpected",
    ),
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
    "PairRows": (
        "PairMax3Expected",
        "PairPredicateExpected",
    ),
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
        "ReturnOnSideEverywhereExpected",
        "ReturnRowEverywhereExpected",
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
    "ret": (
        (
            "ReturnEverywhereExpected",
            "GuardLanesExpected",
            "EndLanesExpected",
            "ReturnRowEverywhereExpected",
            "ReturnOnSideEverywhereExpected",
        ),
        (
            "s_and_b64",
            "s_andn2_b64",
        ),
        (
            "end_lanes",
            "end_side",
            "end_side_mutant",
        ),
    ),
    "ffma": (
        (
            "FloatFmaExpected",
            "FloatSaturateExpected",
            "FloatClampExpected",
            "ElementArithmeticExpected",
            "PairArithmeticExpected",
            "OnceRowExpected",
            "PackedOnceExpected",
            "IdealWordExpected",
            "IdealDoubleExpected",
            "IdealPairExpected",
            "IdealShortExpected",
            "IdealPackedExpected",
            "RoundedHeldExpected",
            "ExactValueExpected",
        ),
        (
            "v_fma_f32",
            "v_fma_f32_clamp",
            "v_fma_f32_normal",
            "v_max_f32",
            "v_min_f32",
        ),
        (
            "value_fma_bf16",
            "value_fma_bf16_sat",
            "value_fma_bf16x2",
            "value_fma_bf16x2_sat",
            "value_fma_f16",
            "value_fma_f16_sat",
            "value_fma_f16x2",
            "value_fma_f16x2_sat",
            "value_fma_f32",
            "value_fma_f32_sat",
            "value_fma_f32x2",
            "value_fma_f32x2_sat",
            "value_fma_f64",
            "value_fma_f64_sat",
        ),
    ),
    "ffmaMix": (
        (
            "FloatFmaMixExpected",
            "FmaHalfExpected",
            "FloatClampExpected",
            "FloatSaturateExpected",
            "IdealMixedExpected",
            "RoundedHeldExpected",
            "ExactValueExpected",
        ),
        (
            "v_cvt_f32_f16",
            "v_fma_f32",
            "v_lshlrev_b32",
        ),
        (),
    ),
    "fmax3": (
        (
            "FloatMax3Expected",
            "DoubleMax3Expected",
            "HalfMax3Expected",
            "PairMax3Expected",
            "ExactValueExpected",
        ),
        ("v_max3_f32",),
        (
            "value_max3_bf16x2",
            "value_max3_f16x2",
            "value_max3_f64",
        ),
    ),
    "fsetp": (
        (
            "FloatPredicateExpected",
            "CompareHalfExpected",
            "HalfPredicateExpected",
            "DoublePredicateExpected",
            "PairPredicateExpected",
            "ExactValueExpected",
        ),
        (
            "v_cmp_eq_f32",
            "v_cmp_gt_f32",
            "v_cmp_o_f32",
            "v_cmp_u_f32",
            "v_cvt_f32_f16",
        ),
        (
            "value_setp_bf16_eq_ordered",
            "value_setp_bf16_eq_unordered",
            "value_setp_bf16_ge_ordered",
            "value_setp_bf16_ge_unordered",
            "value_setp_bf16_gt_ordered",
            "value_setp_bf16_gt_unordered",
            "value_setp_bf16_le_ordered",
            "value_setp_bf16_le_unordered",
            "value_setp_bf16_lt_ordered",
            "value_setp_bf16_lt_unordered",
            "value_setp_bf16_nan_ordered",
            "value_setp_bf16_nan_unordered",
            "value_setp_bf16_ne_ordered",
            "value_setp_bf16_ne_unordered",
            "value_setp_bf16_num_ordered",
            "value_setp_bf16_num_unordered",
            "value_setp_bf16x2_eq_ordered",
            "value_setp_bf16x2_eq_unordered",
            "value_setp_bf16x2_ge_ordered",
            "value_setp_bf16x2_ge_unordered",
            "value_setp_bf16x2_gt_ordered",
            "value_setp_bf16x2_gt_unordered",
            "value_setp_bf16x2_le_ordered",
            "value_setp_bf16x2_le_unordered",
            "value_setp_bf16x2_lt_ordered",
            "value_setp_bf16x2_lt_unordered",
            "value_setp_bf16x2_nan_ordered",
            "value_setp_bf16x2_nan_unordered",
            "value_setp_bf16x2_ne_ordered",
            "value_setp_bf16x2_ne_unordered",
            "value_setp_bf16x2_num_ordered",
            "value_setp_bf16x2_num_unordered",
            "value_setp_f16_eq_ordered",
            "value_setp_f16_eq_unordered",
            "value_setp_f16_ge_ordered",
            "value_setp_f16_ge_unordered",
            "value_setp_f16_gt_ordered",
            "value_setp_f16_gt_unordered",
            "value_setp_f16_le_ordered",
            "value_setp_f16_le_unordered",
            "value_setp_f16_lt_ordered",
            "value_setp_f16_lt_unordered",
            "value_setp_f16_nan_ordered",
            "value_setp_f16_nan_unordered",
            "value_setp_f16_ne_ordered",
            "value_setp_f16_ne_unordered",
            "value_setp_f16_num_ordered",
            "value_setp_f16_num_unordered",
            "value_setp_f16x2_eq_ordered",
            "value_setp_f16x2_eq_unordered",
            "value_setp_f16x2_ge_ordered",
            "value_setp_f16x2_ge_unordered",
            "value_setp_f16x2_gt_ordered",
            "value_setp_f16x2_gt_unordered",
            "value_setp_f16x2_le_ordered",
            "value_setp_f16x2_le_unordered",
            "value_setp_f16x2_lt_ordered",
            "value_setp_f16x2_lt_unordered",
            "value_setp_f16x2_nan_ordered",
            "value_setp_f16x2_nan_unordered",
            "value_setp_f16x2_ne_ordered",
            "value_setp_f16x2_ne_unordered",
            "value_setp_f16x2_num_ordered",
            "value_setp_f16x2_num_unordered",
            "value_setp_f32x2_eq_ordered",
            "value_setp_f32x2_eq_unordered",
            "value_setp_f32x2_ge_ordered",
            "value_setp_f32x2_ge_unordered",
            "value_setp_f32x2_gt_ordered",
            "value_setp_f32x2_gt_unordered",
            "value_setp_f32x2_le_ordered",
            "value_setp_f32x2_le_unordered",
            "value_setp_f32x2_lt_ordered",
            "value_setp_f32x2_lt_unordered",
            "value_setp_f32x2_nan_ordered",
            "value_setp_f32x2_nan_unordered",
            "value_setp_f32x2_ne_ordered",
            "value_setp_f32x2_ne_unordered",
            "value_setp_f32x2_num_ordered",
            "value_setp_f32x2_num_unordered",
            "value_setp_f64_eq_ordered",
            "value_setp_f64_eq_unordered",
            "value_setp_f64_ge_ordered",
            "value_setp_f64_ge_unordered",
            "value_setp_f64_gt_ordered",
            "value_setp_f64_gt_unordered",
            "value_setp_f64_le_ordered",
            "value_setp_f64_le_unordered",
            "value_setp_f64_lt_ordered",
            "value_setp_f64_lt_unordered",
            "value_setp_f64_nan_ordered",
            "value_setp_f64_nan_unordered",
            "value_setp_f64_ne_ordered",
            "value_setp_f64_ne_unordered",
            "value_setp_f64_num_ordered",
            "value_setp_f64_num_unordered",
        ),
    ),
    "cvtPack": (
        (
            "RoundBf16Expected",
            "PackHalfExpected",
            "PackWordsExpected",
            "ExactValueExpected",
        ),
        (
            "round_bf16_integer",
            "v_add3_u32",
            "v_cmp_u_f32",
            "v_cvt_f16_f32",
            "v_lshl_or_b32",
            "v_lshrrev_b32",
        ),
        (),
    ),
    "cvtFromF8x2": (
        (
            "UnpackOcpExpected",
            "UnpackShortFloatsExpected",
            "ExactValueExpected",
        ),
        (),
        (
            "value_ocpunpack_e4m3",
            "value_unpackbytes_e5m2",
        ),
    ),
    "cvtToF8x2": (
        (
            "PackOcpExpected",
            "ExactValueExpected",
        ),
        (),
        (
            "value_ocppack_e4m3",
            "value_ocppack_e5m2",
        ),
    ),
}

# Additions for instructions that only one target has.
# The classes of `docs/amdgpu/differences` that the contract of a row lists. `required.py` has them a second time, and
# `differences.py` compares both with the pages.
INSTRUCTION_DIFFERENCES = {
    "bfe": ("exact-values",),
    "cvt": ("exact-values",),
    "cvtFromF8x2": ("exact-values",),
    "cvtPack": ("exact-values",),
    "cvtToF8x2": ("exact-values",),
    "fbin": ("exact-values",),
    "ffma": ("exact-values",),
    "ffmaMix": ("exact-values",),
    "fmax3": ("exact-values",),
    "fsetp": ("exact-values",),
    "ibin": ("exact-values",),
    "mmaSync": ("exact-values",),
    "redux": ("exact-values",),
    "setp": ("exact-values",),
    "shr": ("exact-values",),
    "wgmma": ("exact-values",),
}

TARGET_INSTRUCTIONS = {
    ("gfx950", "cvtPack"): (("FloatPackBf16Expected",), ("v_cvt_pk_bf16",), ()),
}
