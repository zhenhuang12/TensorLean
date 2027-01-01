"""Independent sign-off contracts. Evidence may reference but never define a contract."""

import hashlib
import json
import re
from dataclasses import dataclass
from pathlib import Path

from instructions import INSTRUCTIONS, STATEMENT_MODULES, TARGET_INSTRUCTIONS
from lean_rows import LEAN_ROWS


@dataclass(frozen=True)
class Check:
    """One proved statement for a PTX declaration.

    `proved` and `disproved` settle the declaration on its whole domain. `served`
    is a proof on the part of the domain where the official program is right. It
    needs two more entries, named by `split_parts`: the refutation on the rest,
    and the proof that both parts together are the domain of the declaration.
    """

    statement_module: str
    statement: str
    theorem: str
    outcome: str = "proved"


@dataclass(frozen=True)
class Skip:
    reason: str
    official_reference: str


@dataclass(frozen=True)
class Contract:
    # Production entries use paths relative to the proof repo. Other checks
    # are owned by the main repo, relative to lean/ or specs/.
    module: str
    checks: dict[str, Check | Skip]
    capture_sha256: str | None = None
    # Cases of the device reports that the evidence must cite: `device_cases` in the one of
    # single instructions, `row_cases` in the one of whole sequences.
    device_cases: tuple[str, ...] = ()
    row_cases: tuple[str, ...] = ()
    # Classes of docs/amdgpu/differences that separate the statements from the PTX ones. A
    # production contract must state them, `()` if every statement is the PTX one.
    differences: tuple[str, ...] | None = None


def split_parts(name):
    """Return the extra entries of a served declaration and their outcomes."""
    return {f"{name}/exceeded": "disproved", f"{name}/domain": "proved"}


def required_checks(names, checks):
    """Return the entries a contract must have for the PTX declarations `names`."""
    required = set(names)
    for name in names:
        if getattr(checks.get(name), "outcome", None) == "served":
            required.update(split_parts(name))
    return required


# Keyed by (target, PTX source). Register only independently reviewed AMD
# statements. Neither the vector fixture nor a launch check proves a whole row.
# Autotuned kernels may have multiple independently proved dispatches.
CONTRACTS: dict[tuple[str, str], Contract | tuple[Contract, ...]] = {}

# Backend-neutral Spec modules that AMD certificates import unchanged. Each entry
# maps an expected statement to its proof. The statements are written from the
# PyTorch, OCP MX, Random123 and AMD ISA definitions.
SHARED_SPEC = {
    "Syntax": (
        "Tensor",
        {
            "CallSyntaxExpected": "call_syntax_expected",
            "ComplementExpected": "complement_expected",
        },
    ),
    "SpecDefinition": (
        "Tensor",
        {
            "SpecDefaultsExpected": "spec_defaults_expected",
            "SpecFieldsExpected": "spec_fields_expected",
        },
    ),
    "TensorOps/Tensor": (
        "Tensor",
        {
            "IndexingExpected": "indexing_expected",
            "NanToNumExpected": "nan_to_num_expected",
            "MemoExpected": "memo_expected",
            "OptionalExpected": "optional_expected",
        },
    ),
    "TensorOps/Linalg": (
        "Tensor",
        {
            "MatmulExpected": "matmul_expected",
            "MatmulRejectsTransposed": "matmul_rejects_transposed",
            "TransposeExpected": "transpose_expected",
            "InverseExpected": "inverse_expected",
        },
    ),
    "TensorOps/Random": (
        "Tensor",
        {
            "PhiloxExpected": "philox_expected",
            "PhiloxZeroRounds": "philox_zero_rounds",
        },
    ),
    "TensorOps/Pointwise": (
        "Ops",
        {
            "AnalyticExpected": "analytic_expected",
            "AnalyticEntrywiseExpected": "analytic_entrywise_expected",
            "ScalarArithmeticExpected": "scalar_arithmetic_expected",
            "ScalarFunctionExpected": "scalar_function_expected",
            "ScalarSideExpected": "scalar_side_expected",
            "ActivationsExpected": "activations_expected",
            "CasesExpected": "cases_expected",
            "CasesEntrywiseExpected": "cases_entrywise_expected",
        },
    ),
    "TensorOps/Reduction": (
        "Ops",
        {
            "SumsExpected": "sums_expected",
            "AmaxExpected": "amax_expected",
            "AmaxMaskedExpected": "amax_masked_expected",
            "BcastExpected": "bcast_expected",
            "SoftmaxExpected": "softmax_expected",
            "SoftmaxMaskedExpected": "softmax_masked_expected",
            "LogsumexpExpected": "logsumexp_expected",
        },
    ),
    "TensorOps/Sorting": (
        "Ops",
        {
            "ArgmaxExpected": "argmax_expected",
            "SortExpected": "sort_expected",
            "ArgsortExpected": "argsort_expected",
            "CumsumExpected": "cumsum_expected",
            "AffineScanExpected": "affine_scan_expected",
            "NonzeroExpected": "nonzero_expected",
            "MaskedSelectExpected": "masked_select_expected",
        },
    ),
    "TensorOps/Indexing": (
        "Indexing",
        {
            "FlatIndexExpected": "flat_index_expected",
            "CdivExpected": "cdiv_expected",
            "MaskedFillExpected": "masked_fill_expected",
            "RepeatExpected": "repeat_expected",
            "CatSplitExpected": "cat_split_expected",
            "ViewExpected": "view_expected",
            "GatherExpected": "gather_expected",
            "IndexAddExpected": "index_add_expected",
            "OneHotExpected": "one_hot_expected",
            "IndexPutExpected": "index_put_expected",
            "ComputedReadExpected": "computed_read_expected",
            "AsIndexExpected": "as_index_expected",
            "VarlenExpected": "varlen_expected",
        },
    ),
    "TensorOps/NN": (
        "Indexing",
        {
            "VarExpected": "var_expected",
            "NormExpected": "norm_expected",
            "RotateExpected": "rotate_expected",
            "RotaryExpected": "rotary_expected",
            "RotaryTableExpected": "rotary_table_expected",
        },
    ),
    "Numerics/Round": (
        "Numerics",
        {
            "RoundEvenExpected": "roundEven_expected",
            "RoundEvenRejectsHalfAway": "roundEven_rejects_half_away",
            "UlpExpected": "ulp_expected",
            "RoundToExpected": "roundTo_expected",
            "SaturateExpected": "saturate_expected",
        },
    ),
    "Numerics/Quant": (
        "Numerics",
        {
            "ScaleUpExpected": "scale_up_expected",
            "ScaleDownExpected": "scale_down_expected",
            "QuantizeExpected": "quantize_expected",
            "ScaleUpCovers": "scale_up_covers",
            "ScaleDownMayExceed": "scale_down_may_exceed",
        },
    ),
    "Attribute": (
        "Attribute",
        {
            "CompiledFromExpected": "compiled_from_expected",
            "SrcKernelTextExpected": "src_kernel_text_expected",
            "KernelAttributeExpected": "kernel_attribute_expected",
        },
    ),
    "Assert": (
        "Assert",
        {
            "AssertValuesOpaque": "assert_values_opaque",
            "AssertValueTypesExpected": "assert_value_types_expected",
            "SourceNamesExpected": "source_names_expected",
            "AssertDefaultsExpected": "assert_defaults_expected",
            "BeforeDefaultsExpected": "before_defaults_expected",
            "AssertChoicesExpected": "assert_choices_expected",
            "CoverTypesExpected": "cover_types_expected",
            "CoverDefaultsExpected": "cover_defaults_expected",
            "CoverWriterSetExpected": "cover_writer_set_expected",
            "BufferAssertDefaultsExpected": "buffer_assert_defaults_expected",
            "AssertsOverSpecExpected": "asserts_over_spec_expected",
        },
    ),
    "Lowering/Layout": (
        "Layout",
        {
            "ElemTypesExpected": "elem_types_expected",
            "ExprArithmeticExpected": "expr_arithmetic_expected",
            "ExprTextExpected": "expr_text_expected",
            "FastDivmodFieldsExpected": "fast_divmod_fields_expected",
            "FastDivmodQuotientExpected": "fast_divmod_quotient_expected",
            "ShapeExpected": "shape_expected",
            "OptionalEntriesExpected": "optional_entries_expected",
            "EntryTypesExpected": "entry_types_expected",
            "ToleranceMetExpected": "tolerance_met_expected",
            "InputEntriesExpected": "input_entries_expected",
            "OutputEntriesExpected": "output_entries_expected",
            "AllocatedEntriesExpected": "allocated_entries_expected",
            "BoxEntriesExpected": "box_entries_expected",
            "LaunchEntriesExpected": "launch_entries_expected",
            "ConditionEntriesExpected": "condition_entries_expected",
            "ComparisonEntriesExpected": "comparison_entries_expected",
            "ReadAsExpected": "read_as_expected",
            "ModifiersExpected": "modifiers_expected",
            "LayoutDefaultsExpected": "layout_defaults_expected",
        },
    ),
    "Lowering/FastDivmodV2": (
        "Divmod",
        {
            "FastDivmodV2Expected": "fast_divmod_v2_expected",
            "FastDivmodV2EncodingExpected": "fast_divmod_v2_encoding_expected",
            "FastDivmodV2OtherExpected": "fast_divmod_v2_other_expected",
            "FastDivmodV2Accepts": "fast_divmod_v2_accepts",
            "FastDivmodV2Rejects": "fast_divmod_v2_rejects",
        },
    ),
    "Numerics/InputRange": (
        "Numerics",
        {"SigmaRangeExpected": "sigma_range_expected"},
    ),
}
# The FP8 encodings differ by target. tests/amdgpu/fp8_hardware.py compared each
# target's conversions on a device.
FP8_FORMATS = {
    "gfx950": {"Gfx950Fp8Expected": "gfx950_fp8_expected"},
    "gfx942": {"Gfx942Fp8Expected": "gfx942_fp8_expected"},
}
FLOAT_FORMATS = {
    "CommonFormatsExpected": "common_formats_expected",
    "FormatRoundExpected": "format_round_expected",
    "FormatNamesExpected": "format_names_expected",
    "SharedNameConflates": "shared_name_conflates",
    "DefaultFormatExpected": "default_format_expected",
}

# Error model of the float instructions. Statements live next to their proofs.
NUMERICS = {
    "StandardModel": {
        "NearestErrorExpected": "nearest_error_expected",
        "FormatErrorExpected": "format_error_expected",
        "DirectedSideExpected": "directed_side_expected",
        "AnyModeErrorExpected": "any_mode_error_expected",
        "WithinSpacingExpected": "within_spacing_expected",
        "SpacingCountExpected": "spacing_count_expected",
        "FormatRangeExpected": "format_range_expected",
        "FormatMarginExpected": "format_margin_expected",
        "OperationErrorExpected": "operation_error_expected",
        "RealRoundExpected": "real_round_expected",
    },
    "Perturbation": {
        "OperandErrorExpected": "operand_error_expected",
        "ProductRelativeExpected": "product_relative_expected",
        "SumRelativeExpected": "sum_relative_expected",
        "CarriedRoundingExpected": "carried_rounding_expected",
        "ExponentialErrorExpected": "exponential_error_expected",
        "RegisterOperandErrorExpected": "register_operand_error_expected",
    },
    "Fold": {
        "FoldSizeExpected": "fold_size_expected",
        "FoldErrorExpected": "fold_error_expected",
        "FmaLoopExpected": "fma_loop_expected",
    },
    "Dyadic": {
        "DyadicArithmeticExpected": "dyadic_arithmetic_expected",
        "DyadicOrderExpected": "dyadic_order_expected",
        "DyadicRationalExpected": "dyadic_rational_expected",
        "DyadicFormatExpected": "dyadic_format_expected",
        "DyadicRegisterExpected": "dyadic_register_expected",
        "DyadicModelExpected": "dyadic_model_expected",
    },
    "Widening": {
        "HighHalfExpected": "high_half_expected",
        "WidenInstructionsExpected": "widen_instructions_expected",
        "WidenPairExpected": "widen_pair_expected",
        "WidenRoundedExpected": "widen_rounded_expected",
    },
    "SignCopy": {
        "SignMaskExpected": "sign_mask_expected",
        "SignOfNumberExpected": "sign_of_number_expected",
        "SignBitExpected": "sign_bit_expected",
        "SignedNumberExpected": "signed_number_expected",
        "SignCopyExpected": "sign_copy_expected",
    },
}
# Codes of every float format, and how the FP8 codes differ between the targets.
FLOAT_CODES = {
    "RegisterFormatsExpected": "register_formats_checked",
    "RoundTripExpected": "round_trip_checked",
    "RoundedHasCodeExpected": "rounded_has_code_checked",
    "NonFiniteCodesExpected": "non_finite_codes_checked",
}
TARGET_CODES = {
    "TargetsDifferExpected": "targets_differ_expected",
    "Bf8NonFiniteExpected": "bf8_non_finite_expected",
}

# Lowered specifications: their expressions, bindings, tactic, and what they say at launch and at exit.
LOWERED_ROWS = {
    "Binding": {
        "WidthExpected": "width_expected",
        "BoundNamesExpected": "bound_names_expected",
        "ElementVarsExpected": "element_vars_expected",
        "FitsExpected": "fits_expected",
        "ReadTypeExpected": "read_type_expected",
        "ReadFormatRejects": "read_format_rejects",
        "ReadWidthRejects": "read_width_rejects",
        "ReadVarExpected": "read_var_expected",
        "ReadVarRejects": "read_var_rejects",
        "ReadTypeExact": "read_type_exact",
        "ReadVarExact": "read_var_exact",
        "ReadEntryExact": "read_entry_exact",
        "BindingFileExact": "binding_file_exact",
        "CapturedBindingExpected": "captured_binding_expected",
        "CapturedBindingRejects": "captured_binding_rejects",
        "TensorMapNamed": "tensor_map_named",
        "KernelEntryExpected": "kernel_entry_expected",
        "SingleFileExpected": "single_file_expected",
        "TargetFormatExpected": "target_format_expected",
        "NamesOfFileExpected": "names_of_file_expected",
        "FileReadersExpected": "file_readers_expected",
        "LaunchNamesExpected": "launch_names_expected",
        "WrapperExpected": "wrapper_expected",
        "KernelNameExpected": "kernel_name_expected",
        "UnknownEncodingRejects": "unknown_encoding_rejects",
        "EntryNameExact": "entry_name_exact",
        "SrcFileExpected": "src_file_expected",
        "SrcFileExact": "src_file_exact",
        "TritonNamesExpected": "triton_names_expected",
        "ClassNamesExpected": "class_names_expected",
        "ListedNamesExpected": "listed_names_expected",
        "NameBindingExpected": "name_binding_expected",
        "NameBindingExact": "name_binding_exact",
        "SubstitutionRejects": "substitution_rejects",
        "LaunchBindingExact": "launch_binding_exact",
        "TritonLaunchExpected": "triton_launch_expected",
        "ListedLaunchExpected": "listed_launch_expected",
    },
    "Lower": {
        "EveryCodeExpected": "every_code_expected",
        "Binary32Expected": "binary32_expected",
        "NarrowFormatsExpected": "narrow_formats_expected",
        "LoadInRange": "load_in_range",
        "DerefExpected": "deref_expected",
        "ExactMemoryExpected": "exact_memory_expected",
        "IntegerExprExpected": "integer_expr_expected",
        "SrcVarExpected": "src_var_expected",
        "PointerArithmeticExpected": "pointer_arithmetic_expected",
        "OperatorsExpected": "operators_expected",
        "CastExpected": "cast_expected",
        "EvaluationOrderExpected": "evaluation_order_expected",
        "RealExprExpected": "real_expr_expected",
        "ElementExprExpected": "element_expr_expected",
        "CellsReadComplete": "cells_read_complete",
        "CellsReadExact": "cells_read_exact",
        "CellsReadCases": "cells_read_cases",
        "EntryValueExpected": "entry_value_expected",
        "IndexExpected": "index_expected",
        "SameExpected": "same_expected",
        "ToleranceExpected": "tolerance_expected",
        "ToleranceRejects": "tolerance_rejects",
        "MatrixViewExpected": "matrix_view_expected",
        "ViewListExpected": "view_list_expected",
        "ScaledViewExpected": "scaled_view_expected",
        "ByFormatViewExpected": "by_format_view_expected",
        "ExtRealExpected": "ext_real_expected",
        "LoadExpected": "load_expected",
        "DerefExact": "deref_exact",
        "ChoiceExact": "choice_exact",
        "EntryTypesExpected": "entry_types_expected",
        "RecordedEntryExpected": "recorded_entry_expected",
        "OptionalEntryExpected": "optional_entry_expected",
        "EveryIndexExpected": "every_index_expected",
        "ToleranceExact": "tolerance_exact",
        "StoredFormatExact": "stored_format_exact",
        "LowerExact": "lower_exact",
    },
    "LoweredSimp": {
        "IndexQuantifiersExpected": "index_quantifiers_expected",
        "IndexIntegersExpected": "index_integers_expected",
        "IndexIntsExact": "index_ints_exact",
        "InShapeExact": "in_shape_exact",
        "LoadIntExpected": "load_int_expected",
        "ElementHoldsExpected": "element_holds_expected",
        "ScaledHoldsExpected": "scaled_holds_expected",
        "LoadTermsExpected": "load_terms_expected",
        "ToleranceTermsExpected": "tolerance_terms_expected",
        "ToleranceViewsExpected": "tolerance_views_expected",
        "WideArgumentsExpected": "wide_arguments_expected",
        "FeatureViewsExpected": "feature_views_expected",
        "NotationViewsExpected": "notation_views_expected",
        "IndexTermsExpected": "index_terms_expected",
        "FormatViewsExpected": "format_views_expected",
        "EntryViewsExpected": "entry_views_expected",
        "PointerViewsExpected": "pointer_views_expected",
        "ExprViewsExpected": "expr_views_expected",
        "ConditionViewsExpected": "condition_views_expected",
        "CastViewsExpected": "cast_views_expected",
        "CompiledRealExpected": "compiled_real_expected",
        "WrittenViewsExpected": "written_views_expected",
        "ConditionalArgumentExpected": "conditional_argument_expected",
        "PointwiseViewsExpected": "pointwise_views_expected",
    },
    "LoweredSpec": {
        "LaunchHoldsExpected": "launch_holds_expected",
        "ExitHoldsExpected": "exit_holds_expected",
        "ComputesExpected": "computes_expected",
        "LaunchMeaningExpected": "launch_meaning_expected",
        "ExitMeaningExpected": "exit_meaning_expected",
        "ComputesMeaningExpected": "computes_meaning_expected",
        "FloatComputesExpected": "float_computes_expected",
        "NoLayoutExpected": "no_layout_expected",
    },
}


def checks(module, namespace, theorems, proved_in=None):
    return {
        statement: Check(
            f"{module}Spec.lean",
            f"{namespace}.{statement}",
            f"{proved_in or namespace}.{theorem}",
        )
        for statement, theorem in theorems.items()
    }


def shared_contract(proof, theorems):
    folder = "AMDGPU/Lowering/Shared/"
    return Contract(
        f"{folder}{proof}.lean",
        {
            statement: Check(
                f"{folder}{proof}Spec.lean",
                f"AMDGPU.Shared.{statement}",
                f"AMDGPU.Shared.{theorem}",
            )
            for statement, theorem in theorems.items()
        },
    )


for shared_name, (shared_proof, shared_theorems) in SHARED_SPEC.items():
    for shared_target in ("gfx950", "gfx942"):
        CONTRACTS[shared_target, f"lean/Spec/{shared_name}.lean"] = shared_contract(
            shared_proof, shared_theorems
        )
for umbrella_target in ("gfx950", "gfx942"):
    CONTRACTS[umbrella_target, "lean/Spec.lean"] = shared_contract(
        "Umbrella",
        {
            "UmbrellaExpected": "umbrella_expected",
            "UmbrellaDeclarations": "umbrella_declarations",
            "UmbrellaNeutral": "umbrella_neutral",
        },
    )
for lowered_target in ("gfx950", "gfx942"):
    for lowered_name, lowered_theorems in LOWERED_ROWS.items():
        lowered_module = f"AMDGPU/Lowering/Contract/{lowered_name}"
        CONTRACTS[lowered_target, f"lean/Spec/Lowering/{lowered_name}.lean"] = Contract(
            f"{lowered_module}.lean",
            checks(lowered_module, "AMDGPU.Lowering.Contract", lowered_theorems),
        )
for format_target, target_formats in FP8_FORMATS.items():
    CONTRACTS[format_target, "lean/Spec/Numerics/FloatFormat.lean"] = shared_contract(
        "Numerics", FLOAT_FORMATS | target_formats
    )
numerics_folder = "AMDGPU/Reconstruct/Numerics/"
numerics_namespace = "AMDGPU.Reconstruct.Numerics"
for numerics_target in ("gfx950", "gfx942"):
    for numerics_name, numerics_theorems in NUMERICS.items():
        numerics_module = f"{numerics_folder}{numerics_name}"
        CONTRACTS[
            numerics_target, f"lean/Reconstruct/Numerics/{numerics_name}.lean"
        ] = Contract(
            f"{numerics_module}.lean",
            checks(numerics_module, numerics_namespace, numerics_theorems),
        )
    CONTRACTS[numerics_target, "lean/PtxSem/Semantics/FloatBits.lean"] = Contract(
        f"{numerics_folder}TargetFormats.lean",
        checks(
            "AMDGPU/Semantics/FloatCode",
            "AMDGPU.FloatCode",
            FLOAT_CODES,
            numerics_namespace,
        )
        | checks(f"{numerics_folder}TargetFormats", numerics_namespace, TARGET_CODES),
    )


def theorem_name(statement):
    return re.sub(r"(?<!^)(?=[A-Z])", "_", statement.split(".")[-1]).lower()


for lean_source, lean_modules in LEAN_ROWS.items():
    lean_part = (
        "Frontend" if lean_source.startswith("lean/Frontend/") else "Reconstruct"
    )
    lean_checks = {
        statement.split(".")[-1]: Check(
            statement_module,
            f"AMDGPU.{statement}",
            f"AMDGPU.Registered.{Path(lean_source).stem}.{theorem_name(statement)}",
        )
        for statement_module, statements in lean_modules.items()
        for statement in statements
    }
    for lean_target in ("gfx950", "gfx942"):
        CONTRACTS[lean_target, lean_source] = Contract(
            f"AMDGPU/{lean_part}/Registered.lean", lean_checks
        )
for row, shared_parts in INSTRUCTIONS.items():
    row_namespace = f"AMDGPU.Lowering.Rows.{row[0].upper()}{row[1:]}"
    for row_target in ("gfx950", "gfx942"):
        target_parts = TARGET_INSTRUCTIONS.get((row_target, row), ((), (), ()))
        row_statements, instruction_cases, sequence_cases = (
            shared + added for shared, added in zip(shared_parts, target_parts)
        )
        row_checks = {
            statement: Check(
                STATEMENT_MODULES[statement],
                f"AMDGPU.Lowering.Rows.{statement}",
                f"{row_namespace}.{theorem_name(statement)}",
            )
            for statement in row_statements
        }
        CONTRACTS[row_target, row] = Contract(
            "AMDGPU/Lowering/Instr/Registered.lean",
            row_checks,
            None,
            instruction_cases,
            sequence_cases,
        )


def contracts_for(target, source):
    registered = CONTRACTS.get((target, source), ())
    return (registered,) if isinstance(registered, Contract) else registered


def proof_records(record, target, source):
    """Pair every reviewed contract with its evidence, never select by evidence alone."""
    rules = contracts_for(target, source)
    if not rules:
        raise ValueError(f"no independent checks registered for {target} {source}")
    if len(rules) == 1 and "variants" not in record:
        return [(rules[0], record)]
    variants = record.get("variants")
    digests = {rule.capture_sha256 for rule in rules}
    if (
        None in digests
        or len(digests) != len(rules)
        or not isinstance(variants, dict)
        or variants.keys() != digests
        or any(not isinstance(item, dict) for item in variants.values())
        or any(key in record for key in ("certificate", "declarations", "launches"))
    ):
        raise ValueError(f"invalid or incomplete dispatch variants for {source}")
    return [(rule, variants[rule.capture_sha256]) for rule in rules]


def capture_digest(data):
    fields = (
        "target",
        "target_id",
        "repository",
        "revision",
        "source_sha256",
        "source_trees",
        "entry",
        "backend",
        "shape_bshd",
        "seed",
        "dtype",
        "check",
        "rtol",
        "atol",
        "launches",
    )
    identity = {key: data[key] for key in fields}
    return hashlib.sha256(
        json.dumps(identity, sort_keys=True, separators=(",", ":")).encode()
    ).hexdigest()


def check_contract(record, target, source, kind, names, root):
    bindings = proof_records(record, target, source)
    primary = bindings[0][0]
    seen = set()
    for contract, evidence in bindings:
        if not contract.checks:
            raise ValueError(f"no independent checks registered for {target} {source}")
        theorems = check_binding(contract, evidence, kind, names, root)
        if seen.intersection(theorems):
            raise ValueError("duplicate proof binding across dispatch variants")
        seen.update(theorems)
        for name, check in contract.checks.items():
            first = primary.checks[name]
            if isinstance(check, Skip) or isinstance(first, Skip):
                if check != first:
                    raise ValueError(f"inconsistent skip across variants for {name}")
            elif (
                check.statement_module != first.statement_module
                or check.statement != first.statement
                or check.outcome != first.outcome
            ):
                raise ValueError(f"inconsistent obligation across variants for {name}")
    return primary


def check_binding(contract, record, kind, names, root):
    production = kind in {"goal", "disproof"}
    if record.get("certificate") != contract.module:
        raise ValueError("certificate does not match the registered module")
    if production:
        if not re.fullmatch(r"[0-9a-f]{64}", contract.capture_sha256 or ""):
            raise ValueError(
                "production contract requires an exact program and launch binding"
            )
        if required_checks(names, contract.checks) != contract.checks.keys():
            raise ValueError("contract does not cover the PTX declarations")
        for name in names:
            if getattr(contract.checks[name], "outcome", None) != "served":
                continue
            for part, outcome in split_parts(name).items():
                if getattr(contract.checks[part], "outcome", None) != outcome:
                    raise ValueError(f"{part} must be {outcome}")
    elif contract.capture_sha256 or not main_module(root, contract.module):
        raise ValueError("invalid main-repo check module")
    items = record.get("declarations")
    if not isinstance(items, dict) or items.keys() != contract.checks.keys():
        raise ValueError("incomplete or unexpected declaration mapping")
    seen = set()
    for name, check in contract.checks.items():
        item = items[name]
        if isinstance(check, Skip):
            if not production or item != {
                "outcome": "skip",
                "reason": check.reason,
                "official_reference": check.official_reference,
            }:
                raise ValueError(f"unapproved skip for {name}")
            continue
        if not main_module(root, check.statement_module):
            raise ValueError("expected statement must belong to the main repo")
        outcomes = {"proved", "disproved"} | ({"served"} if production else set())
        if check.outcome not in outcomes or check.theorem in seen:
            raise ValueError("invalid or duplicate proof binding")
        seen.add(check.theorem)
        fields = {"statement", "theorem", "outcome"}
        allowed = fields | {"axioms_log"} if production else fields
        if (
            not isinstance(item, dict)
            or item.keys() - allowed
            or any(item.get(field) != getattr(check, field) for field in fields)
        ):
            raise ValueError(f"unapproved statement or theorem for {name}")
    if not seen:
        raise ValueError("a pass requires at least one checked theorem")
    return seen


def main_module(root, name):
    relative = Path(name)
    if relative.is_absolute() or ".." in relative.parts or relative.suffix != ".lean":
        return False
    return any((root / package / relative).is_file() for package in ("lean", "specs"))
