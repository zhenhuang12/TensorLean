#!/usr/bin/env python3
"""Compare single instructions on a GPU with the modeled effects in AMDGPU/Semantics/Wave.lean.

  isa_hardware.py run --target gfx942 --output raw.json     compile and run the probe on the GPU
  isa_hardware.py check raw.json --output report.json       compare with Lean, no GPU needed
  isa_hardware.py build --target gfx942                     only compile the probe
  isa_hardware.py predict --target gfx942                   only evaluate the model

Each case is a short instruction sequence that a full wave of 64 lanes runs on registers v40 to v47,
with results in v48 onwards. s[44:47] is a buffer resource for 1024 bytes. The probe is generated from
the cases. It is an independent check of instructions and contains no library kernel.

The model must give the same bits, except that any NaN equals any other NaN where a case is marked
as a float case. The report then counts where the bits of the NaNs come from, which the model leaves to
`Device.nan`. Where the model leaves other bits to `device`, the case names them, all others are compared,
and `measure` checks the open ones against what AMDGPU/Semantics/Accuracy.lean supposes or Device.lean
remarks. The report also holds the measurements.
"""

import argparse
import dataclasses
import hashlib
import json
import math
import os
import random
import re
import struct
import subprocess
import tempfile
from collections import Counter
from collections.abc import Callable
from datetime import datetime, timezone
from fractions import Fraction
from pathlib import Path

import isa_launch

ROOT = Path(__file__).resolve().parents[2]
LLVM_MC = Path(os.environ.get("ROCM_PATH", "/opt/rocm")) / "llvm/bin/llvm-mc"
QUIET = 0x400000
LANES, INPUTS, OUTPUTS, WAVES = 64, 8, 16, 8
SPECIAL = [
    0x00000000, 0x80000000, 0x3F800000, 0xBF800000, 0x00000001, 0x80000001, 0x007FFFFF, 0x00800000,
    0x80800000, 0x7F7FFFFF, 0xFF7FFFFF, 0x7F800000, 0xFF800000, 0x7FC00000, 0x7F800001, 0xFFFFFFFF,
    0x7FFFFFFF, 0x0000001F, 0x00000020, 0x0000003F, 0x00000040, 0x00FFFFFF, 0x3F800001, 0x34000000,
    0x0C0D0E0F, 0x08090A0B, 0x4B000000, 0x7E800000,
]  # fmt: skip


@dataclasses.dataclass
class Case:
    name: str
    code: str
    outputs: int = 1
    inputs: str = "bits"
    is_float: bool = False
    # Whether pairs of results are binary64 codes, whose NaNs may differ too.
    is_double: bool = False
    # Whether the results are binary16 codes, whose NaNs may differ too.
    is_half: bool = False
    # Whether each half of a result is a BF16 code, whose NaNs may differ too.
    is_bf16: bool = False
    # The same for binary16 codes.
    is_halves: bool = False
    only: str | None = None
    # Whether the model leaves the whole result to `device` for these inputs of a lane.
    unclear: Callable | None = None
    # The bits that the model leaves to `device`: (lane, first lane of the wave) to a mask for each output.
    open_bits: Callable | None = None
    # The model only applies `device` to a value that it computes. Gives these values for the inputs of a lane.
    # The default `Device` returns them, so the model must print them. `measure` checks the device.
    operand: Callable | None = None
    # The hypothesis that the device acts as the model does on this other code.
    reference: str | None = None
    # Checks the device by itself, against a hypothesis of Accuracy.lean, a remark in Device.lean or another
    # implementation: (inputs, outputs) of all waves to (failures, measurements).
    measure: Callable | None = None
    # Count where the bits of a NaN in the first output come from, among this many inputs.
    operands: int = 0
    # Whether the model gives the case a meaning.
    modeled: bool = True


# Values of binary32 and bf16.


def to_float(bits):
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def exact(bits):
    return Fraction(to_float(bits))


def exponent(bits):
    return bits >> 23 & 255


def is_nan(bits):
    return exponent(bits) == 255 and bits & 0x7FFFFF != 0


def is_finite(bits):
    return exponent(bits) != 255


def is_denormal(bits):
    return exponent(bits) == 0 and bits & 0x7FFFFF != 0


def ulp(value):
    """Spacing of binary32 around a positive or negative Fraction."""
    magnitude = abs(value)
    power = magnitude.numerator.bit_length() - magnitude.denominator.bit_length()
    if magnitude < Fraction(2) ** power:
        power -= 1
    return Fraction(2) ** (max(power, -126) - 23)


def round32(value):
    """Nearest binary32 value of a Fraction in range, ties to even."""
    if value == 0:
        return Fraction(0)
    step = ulp(value)
    return round(value / step) * step


# Conditions under which the manual is unclear or gfx942 differs from it, see F32.divScale, divFmas and divFixup.


def div_scale_unclear(lane):
    value, denominator, numerator = lane[:3]
    if value not in (denominator, numerator):
        return True
    above, below = exponent(numerator), exponent(denominator)
    if numerator << 1 & 0xFFFFFFFF == 0 or denominator << 1 & 0xFFFFFFFF == 0:
        return False
    if below + 96 <= above or is_denormal(denominator):
        return False
    if below >= 253 or above == 24:
        return True
    smallest = Fraction(2) ** -126
    if not is_finite(numerator):
        return False
    quotient = abs(exact(numerator) / exact(denominator))
    denormal = quotient < smallest
    return (
        denormal != (above + 96 <= below) or denormal and round32(quotient) >= smallest
    )


def fmas_unclear(lane):
    if not all(map(is_finite, lane[:3])):
        return False
    total = round32(exact(lane[0]) * exact(lane[1]) + exact(lane[2]))
    return total != 0 and abs(total) < Fraction(2) ** -126


def fixup_unclear(lane):
    value, denominator, numerator = lane[:3]
    return exponent(numerator) + 150 < exponent(denominator) or is_nan(value)


# Measurements for results the manual only bounds or does not describe.


def documented_accuracy(function, special):
    """1 ULP with denormals flushed, and the results the manual lists."""

    def measure(inputs, outputs):
        failures, worst, flushed = [], 0.0, {"operand": set(), "result": set()}
        for lane, [result] in zip(inputs, outputs, strict=True):
            bits = lane[0]
            if is_nan(bits) or bits in special:
                wanted = special.get(bits)
                same = (
                    is_nan(result)
                    if wanted is None or is_nan(wanted)
                    else result == wanted
                )
                if not same:
                    failures.append(f"{bits:#010x}: {result:#010x}")
                continue
            if is_denormal(bits):
                flushed["operand"].add(result == special[bits & 0x80000000])
                if result != special[bits & 0x80000000]:
                    failures.append(f"denormal {bits:#010x}: {result:#010x}")
                continue
            value = function(to_float(bits))
            if value is None:
                if not is_nan(result):
                    failures.append(f"{bits:#010x}: {result:#010x}, not NaN")
                continue
            largest = Fraction(2) ** 128 - Fraction(2) ** 104
            if result & 0x7FFFFFFF == 0x7F800000:
                if abs(value) < largest or (value < 0) != bool(result >> 31):
                    failures.append(f"{bits:#010x}: {result:#010x}")
                continue
            if is_nan(result):
                failures.append(f"{bits:#010x}: NaN")
                continue
            if 0 < abs(value) < Fraction(2) ** -126:
                flushed["result"].add(exact(result) == 0)
                if exact(result) == 0:
                    continue
            error = abs(exact(result) - value) / (
                ulp(value) if value else Fraction(2) ** -149
            )
            worst = max(worst, float(error))
            if error > 1:
                failures.append(f"{bits:#010x}: {result:#010x}, {float(error):.3f} ULP")
        flushing = {name: sorted(seen) for name, seen in flushed.items()}
        return failures, {"largest_error_ulp": worst, "denormal_flushed": flushing}

    return measure


def handed_to_device(operation):
    """What IsaRun prints for an approximate operation: its operand, marked with the operation."""
    mark = APPROXIMATE.index(operation) + 1 << 8 | 0xA5
    return lambda lane: [lane[0] ^ mark]


# In the order of `mark` in IsaRun.lean.
APPROXIMATE = ["exp", "log", "rcp", "sqrt", "rsq", "rcp_iflag"]


def exp2(value):
    if value >= 128:
        return Fraction(2) ** 128
    if value < -200:
        return Fraction(2) ** -200
    whole = math.floor(value)
    return Fraction(2.0 ** (value - whole)) * Fraction(2) ** whole


EXP = documented_accuracy(
    exp2, {0xFF800000: 0, 0x80000000: 0x3F800000, 0: 0x3F800000, 0x7F800000: 0x7F800000}
)
LOG = documented_accuracy(
    lambda value: Fraction(math.log2(value)) if value > 0 else None,
    {
        0xFF800000: 0xFFC00000,
        0x80000000: 0xFF800000,
        0: 0xFF800000,
        0x3F800000: 0,
        0x7F800000: 0x7F800000,
    },
)
RCP = documented_accuracy(
    lambda value: 1 / Fraction(value),
    {0xFF800000: 0x80000000, 0x80000000: 0xFF800000, 0: 0x7F800000, 0x7F800000: 0},
)

# The square root of a double is exact enough here: its error is below 2^-28 ULP of binary32.
SQRT = documented_accuracy(
    lambda value: Fraction(math.sqrt(value)) if value > 0 else None,
    {0xFF800000: 0xFFC00000, 0x80000000: 0x80000000, 0: 0, 0x40800000: 0x40000000,
     0x7F800000: 0x7F800000},
)  # fmt: skip
RSQ = documented_accuracy(
    lambda value: 1 / Fraction(math.sqrt(value)) if value > 0 else None,
    {0xFF800000: 0xFFC00000, 0x80000000: 0xFF800000, 0: 0x7F800000, 0x40800000: 0x3F000000,
     0x7F800000: 0},
)  # fmt: skip


def sequential(order):
    def total(products, addend):
        for product in order(products):
            addend = round32(addend + product)
        return addend

    return total


def pairwise(products, addend):
    values = list(products)
    while len(values) > 1:
        values = [round32(sum(values[k : k + 2])) for k in range(0, len(values), 2)]
    return round32(values[0] + addend)


ACCUMULATIONS = {
    "ascending": sequential(lambda products: products),
    "descending": sequential(lambda products: products[::-1]),
    "exact_sum": lambda products, addend: round32(sum(products) + addend),
    "pairwise": pairwise,
}


def matrix(side, depth, a, b, addend=None):
    """Compare D = A * B + C. `a` and `b` are the first input words of the factors, `addend` the first
    word of C or a constant Fraction. The layout is that of section 7.1.4."""
    per_lane = depth * side // LANES
    group = LANES // side

    def item(wave, first, lane, index):
        return exact(
            (wave[lane][first + index // 2] >> 16 * (index % 2) & 0xFFFF) << 16
        )

    def measure(inputs, outputs):
        failures, matches, count = [], dict.fromkeys(ACCUMULATIONS, 0), 0
        for start in range(0, len(inputs), LANES):
            wave, results = (
                inputs[start : start + LANES],
                outputs[start : start + LANES],
            )
            for i in range(side):
                for j in range(side):
                    products = []
                    for k in range(depth):
                        shift = side * (k // per_lane)
                        products.append(
                            item(wave, a, i + shift, k % per_lane)
                            * item(wave, b, j + shift, k % per_lane)
                        )
                    register, lane = (
                        i % 4 + 4 * (i // (4 * group)),
                        j + side * (i // 4 % group),
                    )
                    constant = isinstance(addend, Fraction)
                    initial = (
                        addend if constant else exact(wave[lane][addend + register])
                    )
                    result = results[lane][register]
                    count += 1
                    if not is_finite(result):
                        failures.append(f"D[{i},{j}] = {result:#010x}")
                        continue
                    scale = sum(map(abs, products)) + abs(initial)
                    error = abs(exact(result) - sum(products) - initial)
                    if error > (depth + 1) * ulp(scale) if scale else error:
                        failures.append(f"D[{i},{j}] = {to_float(result)}")
                    for name, accumulate in ACCUMULATIONS.items():
                        matches[name] += accumulate(products, initial) == exact(result)
        return failures, {"elements": count, "equal_to": matches}

    return measure


def fused_order(inputs, outputs):
    """Products 1 and 3 * 2^-25 up to a common power of two, other products and the addend are zero. Fused
    multiply-adds in any order round the sum to the number after 1."""
    mantissas = Counter(
        f"{word & 0x7FFFFF:#x}" for words in outputs[:LANES] for word in words
    )
    return [], {"mantissas": dict(mantissas), "mantissa_of_any_fused_order": "0x1"}


def transpose(inputs, outputs):
    """The lane and item each half comes from. Every wave must agree."""
    sources = set()
    for start in range(0, len(inputs), LANES):
        origin = {}
        for lane, words in enumerate(inputs[start : start + LANES]):
            for item in range(4):
                origin[words[4 + item // 2] >> 16 * (item % 2) & 0xFFFF] = (lane, item)
        halves = [
            origin.get(words[item // 2] >> 16 * (item % 2) & 0xFFFF)
            for words in outputs[start : start + LANES]
            for item in range(4)
        ]
        sources.add(tuple(halves))
    if len(sources) != 1:
        return ["the mapping depends on more than the lane"], {}
    [mapping] = sources
    return [], {
        "source_lane_and_item": [
            mapping[4 * lane : 4 * lane + 4] for lane in range(LANES)
        ]
    }


SETTLE = "; s_nop 15"
WAIT = "; s_waitcnt vmcnt(0) lgkmcnt(0)"


def vector_cases():
    """One-line operations: v48 = op(v40, v41, v42)."""
    yield from [
        Case("s_vmov", "v_mov_b32 v48, v40"),
        Case("v_mov_literal", "v_mov_b32 v48, 0x12345678"),
        Case("v_bfrev", "v_bfrev_b32 v48, v40"),
        Case("v_accvgpr", "v_accvgpr_write_b32 a3, v40; s_nop 3; v_accvgpr_read_b32 v48, a3"),
        Case("v_and_sdwa", "v_and_b32_sdwa v48, v40, v41 dst_sel:DWORD dst_unused:UNUSED_PAD "
             "src0_sel:WORD_1 src1_sel:DWORD"),
    ]  # fmt: skip
    for name in ["v_and_b32", "v_or_b32", "v_xor_b32", "v_lshlrev_b32", "v_lshrrev_b32", "v_add_u32",
                 "v_mul_u32_u24", "v_mul_lo_u32"]:  # fmt: skip
        yield Case(name, f"{name} v48, v40, v41")
    for name in ["v_add_f32", "v_sub_f32", "v_mul_f32", "v_max_f32"]:
        yield Case(name, f"{name} v48, v40, v41", is_float=True)
    yield Case("v_add_f32_negated", "v_add_f32 v48, -v40, -v41", is_float=True)
    # The model evaluates powers exactly, so the exponents stay within 300.
    yield Case(
        "v_ldexp_f32", "v_ldexp_f32 v48, v40, v41", inputs="shift", is_float=True
    )
    for name in ["v_add_lshl_u32", "v_add3_u32", "v_xad_u32", "v_lshl_add_u32", "v_lshl_or_b32",
                 "v_and_or_b32", "v_or3_b32", "v_bfe_i32", "v_perm_b32"]:  # fmt: skip
        yield Case(name, f"{name} v48, v40, v41, v42")
    yield Case("v_bfe_i32_small", "v_bfe_i32 v48, v40, v41, v42", inputs="shift")
    yield Case("v_perm_b32_codes", "v_perm_b32 v48, v40, v41, v42", inputs="selectors")
    yield Case("v_fma_f32", "v_fma_f32 v48, v40, v41, v42", is_float=True)
    yield Case(
        "v_fma_f32_normal",
        "v_fma_f32 v48, -v40, v41, v42",
        inputs="normal",
        is_float=True,
    )
    yield Case("v_max3_f32", "v_max3_f32 v48, v40, v41, v42", is_float=True)
    yield Case(
        "v_fmac_f32", "v_mov_b32 v48, v42; v_fmac_f32 v48, v40, v41", is_float=True
    )
    yield Case("v_fmamk_f32", "v_fmamk_f32 v48, v40, 0x3f8ccccd, v41", is_float=True)
    for table in [0x78, 0x1E, 0xE4]:
        yield Case(f"v_bitop3_{table:x}", f"v_bitop3_b32 v48, v40, v41, v42 bitop3:{table:#x}",
                   only="gfx950")  # fmt: skip
    yield Case(
        "v_cvt_pk_bf16",
        "v_cvt_pk_bf16_f32 v48, v40, v41",
        only="gfx950",
        is_bf16=True,
        measure=bf16_pair,
    )
    yield Case("v_mad_u64_u32", "v_mad_u64_u32 v[48:49], s[40:41], v40, v41, v[42:43]; s_nop 1; "
               "v_mov_b32 v50, s40; v_mov_b32 v51, s41", outputs=4)  # fmt: skip
    for name in ["add", "mul"]:
        yield Case(f"v_pk_{name}_f32", f"v_pk_{name}_f32 v[48:49], v[40:41], v[42:43]", outputs=2,
                   is_float=True)  # fmt: skip
        yield Case(f"v_pk_{name}_f32_select",
                   f"v_pk_{name}_f32 v[48:49], v[40:41], v[42:43] op_sel:[1,0] op_sel_hi:[0,1] "
                   "neg_lo:[1,0] neg_hi:[0,1]", outputs=2, is_float=True)  # fmt: skip
    yield Case("v_pk_fma_f32", "v_pk_fma_f32 v[48:49], v[40:41], v[42:43], v[44:45]", outputs=2,
               is_float=True)  # fmt: skip
    yield Case(
        "v_pk_mov_b32",
        "v_pk_mov_b32 v[48:49], v[40:41], v[42:43] op_sel:[1,0]",
        outputs=2,
    )
    for name in ["gt_i32", "eq_u32", "eq_f32", "gt_f32", "neq_f32", "o_f32"]:
        yield Case(f"v_cmp_{name}", f"v_cmp_{name} s[40:41], v40, v41; s_nop 1; v_mov_b32 v48, s40; "
                   "v_mov_b32 v49, s41; v_cndmask_b32 v50, v42, v43, s[40:41]", outputs=3)  # fmt: skip


def wide_cases():
    """64-bit integer operations, comparisons with modifiers, and sub-word operands."""
    flags = "; s_nop 1; v_mov_b32 v48, s40; v_mov_b32 v49, s41"
    scalars = "v_readfirstlane_b32 s42, v42; v_readfirstlane_b32 s43, v43; s_nop 1; "
    yield Case("v_mov_b64", f"{scalars}v_mov_b64 v[48:49], v[40:41]; v_mov_b64 v[50:51], s[42:43]; "
               "v_mov_b64 v[52:53], -3; v_mov_b64 v[54:55], 0x7ffffffe", outputs=8)  # fmt: skip
    for shift in range(5):
        yield Case(f"v_lshl_add_u64_{shift}", f"v_lshl_add_u64 v[48:49], v[40:41], {shift}, v[42:43]",
                   outputs=2)  # fmt: skip
    yield Case("v_lshl_add_u64_scalar", f"{scalars}v_lshl_add_u64 v[48:49], s[42:43], 3, v[40:41]; "
               "v_lshl_add_u64 v[50:51], v[40:41], 2, -5", outputs=4)  # fmt: skip
    for kind in ["i64", "u64"]:
        for name in ["lt", "eq", "le", "gt", "ne", "ge"]:
            # Half of the lanes compare equal upper words.
            yield Case(f"v_cmp_{name}_{kind}", f"v_and_b32 v50, 1, v44; v_cmp_eq_u32 vcc, 0, v50; "
                       f"v_cndmask_b32 v43, v43, v41, vcc; v_cmp_{name}_{kind} s[40:41], v[40:41], v[42:43]"
                       f"{flags}; v_cmp_{name}_{kind} vcc, 0, v[40:41]; s_nop 1; v_mov_b32 v50, vcc_lo; "
                       "v_mov_b32 v51, vcc_hi", outputs=4)  # fmt: skip
    for name in ["lt", "le", "ge", "lg", "nge", "nlg", "ngt", "nle", "nlt"]:
        yield Case(
            f"v_cmp_{name}_f32",
            f"v_cmp_{name}_f32 s[40:41], v40, v41{flags}",
            outputs=2,
        )
        yield Case(f"v_cmp_{name}_f32_sign", f"v_cmp_{name}_f32 s[40:41], |v40|, -v41{flags}; "
                   f"v_cmp_{name}_f32 s[40:41], -|v40|, v42; s_nop 1; v_mov_b32 v50, s40; "
                   "v_mov_b32 v51, s41", outputs=4)  # fmt: skip
    for name in ["u64_u32", "i64_i32"]:
        yield Case(f"v_mad_{name}_constant", f"v_mad_{name} v[50:51], s[40:41], v40, v41, 0; "
                   f"v_mad_{name} v[52:53], vcc, v40, v41, -7{flags}; s_nop 1; v_mov_b32 v54, vcc_lo; "
                   "v_mov_b32 v55, vcc_hi", outputs=8)  # fmt: skip
    for low, high in [("subrev", "subbrev")]:
        yield Case(f"v_{high}_co_u32", f"v_{low}_co_u32 v50, vcc, v40, v42; "
                   f"v_{high}_co_u32 v51, s[40:41], v41, v43, vcc{flags}", outputs=4)  # fmt: skip
    for name in ["v_mul_i32_i24", "v_subrev_u32", "v_lshlrev_b16", "v_lshrrev_b16", "v_add_u16",
                 "v_sub_u16"]:  # fmt: skip
        yield Case(name, f"{name} v48, v40, v41")
    yield Case("v_sub_u32_clamp", "v_sub_u32_e64 v48, v40, v41 clamp; v_sub_u32_e64 v49, v41, 3 clamp",
               outputs=2)  # fmt: skip
    for name in ["v_min3_i32", "v_med3_i32", "v_mad_u32_u24"]:
        yield Case(name, f"{name} v48, v40, v41, v42; {name} v49, v40, v40, v41; {name} v50, v41, v40, v40",
                   outputs=3)  # fmt: skip
    yield Case("v_accvgpr_mov", "v_accvgpr_write_b32 a2, v40; s_nop 3; v_accvgpr_mov_b32 a3, a2; s_nop 3; "
               "v_accvgpr_read_b32 v48, a3")  # fmt: skip
    yield Case("v_subrev_f32", "v_subrev_f32 v48, v40, v41", is_float=True)
    yield Case("v_maximum3_f32", "v_maximum3_f32 v48, v40, v41, v42; v_maximum3_f32 v49, v40, 0, 0",
               outputs=2, is_float=True, only="gfx950")  # fmt: skip
    for name in ["add", "mul"]:
        yield Case(f"v_pk_{name}_f32_constant", f"v_pk_{name}_f32 v[48:49], v[40:41], 1.0 op_sel_hi:[1,0]",
                   outputs=2, is_float=True)  # fmt: skip
    yield Case("v_pk_fma_f32_constant", "v_pk_fma_f32 v[48:49], v[40:41], v[42:43], 2.0 op_sel_hi:[1,1,0]",
               outputs=2, is_float=True)  # fmt: skip
    yield Case("v_bitop3_b16", "v_bitop3_b16 v48, v40, v41, v42 bitop3:0x28; v_mov_b32 v49, v43; "
               "v_bitop3_b16 v49, v40, v41, 1 bitop3:0xe4", outputs=2, only="gfx950",
               measure=bitop3_half, open_bits=lambda *_: [0xFFFF0000] * 2)  # fmt: skip
    parts = ["DWORD", "WORD_0", "WORD_1", "BYTE_0", "BYTE_1", "BYTE_2", "BYTE_3"]
    for index, part in enumerate(parts):
        other = parts[(index + 3) % len(parts)]
        operands = f"dst_unused:UNUSED_PAD src0_sel:{part} src1_sel:{other}"
        lines = [
            f"{name} v{48 + k}, v40, v41 dst_sel:DWORD {operands}"
            for k, name in enumerate(["v_add_u32_sdwa", "v_sub_u32_sdwa", "v_and_b32_sdwa",
                                      "v_or_b32_sdwa", "v_lshrrev_b32_sdwa"])
        ]  # fmt: skip
        first, second = (
            ("v40" if part == "DWORD" else "sext(v40)"),
            ("v41" if other == "DWORD" else "sext(v41)"),
        )
        lines += [
            f"v_xor_b32_sdwa v53, {first}, {second} dst_sel:DWORD {operands}",
            f"v_lshlrev_b32_sdwa v54, v42, v41 dst_sel:{part} dst_unused:UNUSED_PAD src0_sel:DWORD src1_sel:DWORD",
            f"v_subrev_u32_sdwa v55, v40, v41 dst_sel:{part} {operands}",
        ]
        yield Case(f"sdwa_{part.lower()}", "; ".join(lines), outputs=8)
    yield Case("v_cndmask_sdwa", "v_cmp_gt_i32 vcc, v42, v43; v_cndmask_b32_sdwa v48, v40, v41, vcc "
               "dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:DWORD src1_sel:WORD_1; "
               "v_cndmask_b32_sdwa v49, v40, v41, vcc dst_sel:DWORD dst_unused:UNUSED_PAD "
               "src0_sel:BYTE_2 src1_sel:WORD_0", outputs=2)  # fmt: skip


def bitop3_half(inputs, outputs):
    """The truth table on the lower halves. The manual does not mention the upper one, which gfx950 keeps."""
    failures, uppers = [], Counter()
    for lane, results in zip(inputs, outputs, strict=True):
        for table, third, before, result in [
            (0x28, lane[2], 0, results[0]),
            (0xE4, 1, lane[3], results[1]),
        ]:
            wanted = sum(
                (table >> (4 * (lane[0] >> k & 1) + 2 * (lane[1] >> k & 1) + (third >> k & 1)) & 1) << k
                for k in range(16)
            )  # fmt: skip
            if result & 0xFFFF != wanted:
                failures.append(f"{lane[:3]}: {result:#010x}")
            kept = result >> 16 == before >> 16
            if not kept:
                failures.append(f"upper half {before >> 16:#06x}: {result:#010x}")
            if before >> 16:
                uppers["preserved" if kept else "other"] += 1
    return failures, {"upper_half_that_was_not_zero": dict(uppers)}


def convert_cases():
    names = [
        "v_cvt_f32_i32", "v_cvt_f32_u32", "v_cvt_u32_f32", "v_cvt_i32_f32", "v_floor_f32", "v_ceil_f32",
        "v_trunc_f32", "v_rndne_f32",
    ]  # fmt: skip
    for name in names:
        yield Case(name, f"{name} v48, v40; {name} v49, v41; {name} v50, v42", outputs=3,
                   inputs="convert", is_float=True)  # fmt: skip
    yield Case("v_cvt_f16_f32", "v_cvt_f16_f32 v48, v40; v_cvt_f16_f32 v49, v41; v_cvt_f16_f32 v50, v43",
               outputs=3, inputs="half", is_half=True)  # fmt: skip
    yield Case("v_cvt_f32_f16", "v_cvt_f32_f16 v48, v42; v_cvt_f32_f16 v49, v41", outputs=2, inputs="half",
               is_float=True)  # fmt: skip
    yield Case("v_convert_neg", "v_cvt_u32_f32_e64 v48, -v40; v_cvt_i32_f32_e64 v49, -v41; "
               "v_floor_f32_e64 v50, -v40; v_rndne_f32_e64 v51, -v42", outputs=4, inputs="convert",
               is_float=True)  # fmt: skip
    yield Case(
        "v_cvt_f16_f32_neg", "v_cvt_f16_f32_e64 v48, -v40", inputs="half", is_half=True
    )
    for name in ["v_add_f32_e64", "v_mul_f32_e64", "v_max_f32_e64", "v_min_f32_e64"]:
        yield Case(f"{name}_clamp", f"{name} v48, v40, v41 clamp; {name} v49, v42, v43 clamp",
                   outputs=2, inputs="clamp")  # fmt: skip
    yield Case("v_fma_f32_clamp", "v_fma_f32 v48, v40, v41, v42 clamp", inputs="clamp")
    yield Case(
        "v_max3_f32_clamp", "v_max3_f32 v48, v40, v41, v42 clamp", inputs="clamp"
    )
    yield Case("v_min_f32_denormal", "v_min_f32 v48, v40, v41", is_float=True)


def integer_cases():
    """Integer opcodes that the captured kernels do not use."""
    for name in ["v_not_b32", "v_ffbh_u32", "v_ffbh_i32"]:
        yield Case(name, f"{name} v48, v40")
        yield Case(f"{name}_small", f"{name} v48, v41", inputs="shift")
    for name in ["v_min_i32", "v_max_i32", "v_min_u32", "v_max_u32", "v_ashrrev_i32", "v_sub_u32",
                 "v_mul_hi_u32", "v_mul_hi_i32", "v_bcnt_u32_b32", "v_bfm_b32", "v_pk_add_u16",
                 "v_pk_sub_u16"]:  # fmt: skip
        yield Case(name, f"{name} v48, v40, v41")
    yield Case("v_min_f32", "v_min_f32 v48, v40, v41", is_float=True)
    for name in ["v_bfe_u32", "v_bfi_b32", "v_alignbit_b32"]:
        yield Case(name, f"{name} v48, v40, v41, v42")
        yield Case(f"{name}_small", f"{name} v48, v40, v41, v42", inputs="shift")
    for name in ["v_lshlrev_b64", "v_lshrrev_b64", "v_ashrrev_i64"]:
        yield Case(name, f"{name} v[48:49], v42, v[40:41]", outputs=2)
        yield Case(
            f"{name}_small",
            f"{name} v[48:49], v42, v[40:41]",
            outputs=2,
            inputs="shift",
        )
    flags = "; s_nop 1; v_mov_b32 v50, s40; v_mov_b32 v51, s41"
    yield Case(
        "v_mad_i64_i32",
        f"v_mad_i64_i32 v[48:49], s[40:41], v40, v41, v[42:43]{flags}",
        outputs=4,
    )
    # 64-bit sums and differences of v[40:41] and v[42:43].
    for low, high in [("add", "addc"), ("sub", "subb")]:
        yield Case(f"v_{high}_co_u32", f"v_{low}_co_u32 v48, vcc, v40, v42; "
                   f"v_{high}_co_u32 v49, s[40:41], v41, v43, vcc{flags}", outputs=4)  # fmt: skip
    # Lanes outside EXEC get a zero carry bit.
    yield Case("v_add_co_u32_exec", "s_mov_b64 exec, 48; v_add_co_u32 v48, s[40:41], v40, v41; "
               f"s_mov_b64 exec, -1{flags}", outputs=4)  # fmt: skip
    for name in ["lt_i32", "eq_i32", "le_i32", "ne_i32", "ge_i32", "lt_u32", "le_u32", "gt_u32",
                 "ne_u32", "ge_u32", "u_f32"]:  # fmt: skip
        yield Case(
            f"v_cmp_{name}", f"v_cmp_{name} s[40:41], v40, v41{flags}", outputs=4
        )
    yield Case("v_mbcnt", "v_readfirstlane_b32 s40, v40; v_readfirstlane_b32 s41, v41; s_nop 1; "
               "v_mbcnt_lo_u32_b32 v48, s40, v42; v_mbcnt_hi_u32_b32 v48, s41, v48; "
               "v_mbcnt_lo_u32_b32 v49, -1, 0; v_mbcnt_hi_u32_b32 v49, -1, v49", outputs=2)  # fmt: skip


def bf16_pair(inputs, outputs):
    """Round to nearest even. The manual does not name the NaN payload."""
    failures = []
    for lane, [result] in zip(inputs, outputs, strict=True):
        for index in range(2):
            bits, half = lane[index], result >> 16 * index & 0xFFFF
            if is_nan(bits):
                same = half & 0x7F80 == 0x7F80 and half & 0x7F != 0
            else:
                same = half == (bits + 0x7FFF + (bits >> 16 & 1)) >> 16 & 0xFFFF
            if not same:
                failures.append(f"{bits:#010x}: {half:#06x}")
    return failures, {}


def bf16_pair_flushed(inputs, outputs):
    """The same with binary32 denormals flushed."""
    flushed = [
        [word & 1 << 31 if is_denormal(word) else word for word in lane]
        for lane in inputs
    ]
    return bf16_pair(flushed, outputs)


def bf16_payloads(inputs, outputs):
    failures, _ = bf16_pair(inputs, outputs)
    found = Counter()
    for lane, [result] in zip(inputs, outputs, strict=True):
        for index in range(2):
            bits, half = lane[index], result >> 16 * index & 0xFFFF
            if is_nan(bits):
                kind = "quiet" if bits & QUIET else "signaling"
                same = half == (bits | QUIET) >> 16
                found[f"{kind}: {'quieted input' if same else f'{half:#06x}'}"] += 1
    return failures, {"nan_results": dict(sorted(found.items()))}


def nan_origin(operands, result):
    """The operands as `q`uiet NaN, `s`ignaling NaN or `-`, and where the bits of the NaN come from."""
    kinds = "".join(
        "-" if not is_nan(bits) else "q" if bits & QUIET else "s" for bits in operands
    )
    origins = [
        f"{'quieted ' if bits != result else ''}{'abc'[index]}{sign}"
        for index, bits in enumerate(operands)
        if is_nan(bits)
        for sign, flip in [("", 0), (" with the sign flipped", 1 << 31)]
        if result in (bits ^ flip, bits ^ flip | QUIET)
    ]
    return f"{kinds}: {origins[0] if origins else f'{result:#010x}'}"


def scaled_fmas(inputs, outputs):
    """How the result with VCC set is scaled. The manual says 2^32 after rounding. Both devices do what
    `Device.divFmas` remarks."""
    failures, found = [], Counter()
    for lane, [result] in zip(inputs, outputs, strict=True):
        if fma_is_nan(lane) != is_nan(result):
            failures.append(f"{lane[:3]}: {result:#010x}, NaN or not")
        if not all(map(is_finite, lane[:3])):
            continue
        total = exact(lane[0]) * exact(lane[1]) + exact(lane[2])
        up = exponent(lane[2]) > 127
        candidates = {
            "2^32 after rounding": round32(round32(total) * 2**32),
            "exact 2^64 or 2^-64": round32(total * Fraction(2) ** (64 if up else -64)),
        }
        for name, value in candidates.items():
            seen = value == exact(result) if is_finite(result) else abs(value) >= 2**128
            found[name] += seen
        if not seen:
            failures.append(f"{lane[:3]}: {result:#010x}, not 2^64 or 2^-64")
        found["finite inputs"] += 1
    return failures, {"scaled": dict(found)}


def fma_is_nan(lane):
    a, b, c = (abs(to_float(word)) for word in lane[:3])
    negative = (lane[0] ^ lane[1] ^ lane[2]) >> 31
    infinite = math.inf in (a, b)
    return (
        math.isnan(a * b)
        or math.isnan(c)
        or infinite
        and c == math.inf
        and bool(negative)
    )


def masked_product(inputs, outputs):
    """Which lanes a product writes. Registers v48 to v51 hold zeros before. The manual says that EXEC is ignored,
    but on both devices the second factor counts as zero in inactive lanes, and a column of the result keeps the
    zeros if none of the lanes with its second factor is active. The model has no result unless all are active."""
    written = Counter(
        index % LANES for index, words in enumerate(outputs) if any(words)
    )
    return [], {"written_lanes": sorted(written)}


def open_cases():
    """Operations whose result the manual bounds or leaves open in part."""
    yield Case(
        "v_exp_f32",
        "v_exp_f32 v48, v40",
        inputs="exponent",
        measure=EXP,
        operand=handed_to_device("exp"),
    )
    yield Case(
        "v_exp_f32_bits",
        "v_exp_f32 v48, v40",
        measure=EXP,
        operand=handed_to_device("exp"),
    )
    yield Case(
        "v_log_f32", "v_log_f32 v48, v40", measure=LOG, operand=handed_to_device("log")
    )
    yield Case(
        "v_rcp_f32", "v_rcp_f32 v48, v40", measure=RCP, operand=handed_to_device("rcp")
    )
    yield Case(
        "v_rcp_iflag_f32",
        "v_rcp_iflag_f32 v48, v40",
        measure=RCP,
        operand=handed_to_device("rcp_iflag"),
    )
    yield Case(
        "v_sqrt_f32",
        "v_sqrt_f32 v48, v40",
        measure=SQRT,
        operand=handed_to_device("sqrt"),
    )
    yield Case(
        "v_rsq_f32", "v_rsq_f32 v48, v40", measure=RSQ, operand=handed_to_device("rsq")
    )
    scale = "v_div_scale_f32 v48, s[40:41], v40, v41, v42; s_nop 1; v_mov_b32 v49, s40; v_mov_b32 v50, s41"
    # The mask holds one bit for each lane, so it is only compared where no lane is unclear.
    yield Case("v_div_scale_f32_denominator", scale, inputs="divide", is_float=True, outputs=1,
               unclear=div_scale_unclear)  # fmt: skip
    yield Case("v_div_scale_f32_numerator", scale, inputs="divide_numerator", is_float=True, outputs=1,
               unclear=div_scale_unclear)  # fmt: skip
    yield Case("v_div_scale_f32_normal", scale, inputs="divide_normal", is_float=True, outputs=3,
               unclear=div_scale_unclear)  # fmt: skip
    fmas = "v_div_fmas_f32 v48, v40, v41, v42"
    yield Case("v_div_fmas_f32_plain", f"s_mov_b64 vcc, 0; s_nop 4; {fmas}", is_float=True,
               unclear=fmas_unclear)  # fmt: skip
    yield Case(
        "v_div_fmas_f32_scaled",
        f"s_mov_b64 vcc, -1; s_nop 4; {fmas}",
        measure=scaled_fmas,
        operand=lambda lane: lane[:1],
        is_float=True,
    )
    yield Case("v_div_fixup_f32", "v_div_fixup_f32 v48, v40, v41, v42", is_float=True,
               unclear=fixup_unclear)  # fmt: skip


def lane_cases():
    for control in ["quad_perm:[1,2,3,0]", "quad_perm:[2,2,0,3]", "row_ror:1", "row_ror:8", "row_ror:12",
                    "row_half_mirror", "row_shr:1", "row_shr:7", "row_shr:15", "row_bcast:15",
                    "row_bcast:31"]:  # fmt: skip
        name = re.sub(r"\W+", "_", control).strip("_")
        masks = "row_mask:0xf bank_mask:0xf bound_ctrl:1"
        yield Case(f"v_mov_dpp_{name}", f"v_mov_b32_dpp v48, v40 {control} {masks}")
        yield Case(f"v_mov_dpp_{name}_exec",
                   f"s_mov_b32 exec_lo, 0x5a3c0ff1; s_nop 4; v_mov_b32_dpp v48, v40 {control} {masks}; "
                   "s_mov_b64 exec, -1")  # fmt: skip
    for rows in ("0xa", "0xc", "0x1"):
        yield Case(f"v_mov_dpp_rows_{rows}", f"v_mov_b32 v48, v41; s_nop 1; v_mov_b32_dpp v48, v40 "
                   f"row_bcast:15 row_mask:{rows} bank_mask:0xf bound_ctrl:1")  # fmt: skip
    yield Case("v_permlane16_swap",
               "v_mov_b32 v48, v40; v_mov_b32 v49, v41; s_nop 1; v_permlane16_swap_b32 v48, v49",
               outputs=2, only="gfx950")  # fmt: skip
    yield Case("v_add_dpp", "v_add_f32_dpp v48, v40, v41 row_ror:8 row_mask:0xf bank_mask:0xf bound_ctrl:1",
               is_float=True)  # fmt: skip
    yield Case("v_readlane", "v_readlane_b32 s40, v40, 37; s_nop 1; v_mov_b32 v48, s40")
    yield Case(
        "v_writelane",
        "s_mov_b32 s40, 0x89abcdef; v_mov_b32 v48, v40; v_writelane_b32 v48, s40, 41",
    )
    yield Case("v_readfirstlane", "s_mov_b64 exec, 48; v_readfirstlane_b32 s40, v40; "
               "s_mov_b64 exec, -1; s_nop 1; v_mov_b32 v48, s40")  # fmt: skip
    yield Case("v_permlane32_swap",
               "v_mov_b32 v48, v40; v_mov_b32 v49, v41; s_nop 1; v_permlane32_swap_b32 v48, v49",
               outputs=2, only="gfx950")  # fmt: skip


def maximum_flag(signed):
    """The maximum, and SCC. The manual sets SCC for equal operands, but `Device.maxTie` is false on both devices."""

    def measure(inputs, outputs):
        failures, ties = [], Counter()
        for start in range(0, len(inputs), LANES):
            a, b = (
                word - (word >> 31 << 32 if signed else 0) for word in inputs[start][:2]
            )
            for value, _, flag in outputs[start : start + LANES]:
                if a == b:
                    ties[f"SCC = {flag}"] += 1
                if value != max(a, b) & 0xFFFFFFFF or flag != (a > b):
                    failures.append(f"max({a}, {b}) = {value:#x}, SCC = {flag}")
        return failures, {"equal_operands": dict(ties)}

    return measure


def scalar_cases():
    """Scalar operations on the first lane's inputs."""
    load = "v_readfirstlane_b32 s40, v40; v_readfirstlane_b32 s41, v41; " \
        "v_readfirstlane_b32 s42, v42; v_readfirstlane_b32 s43, v43; s_nop 1; "  # fmt: skip
    flag = "; s_cselect_b32 s52, 1, 0"
    result = "; s_nop 1; v_mov_b32 v48, s50; v_mov_b32 v49, s51; v_mov_b32 v50, s52"
    for name in ["s_add_i32", "s_sub_i32", "s_and_b32", "s_lshl_b32", "s_lshr_b32", "s_ashr_i32",
                 "s_mul_i32", "s_add_u32", "s_sub_u32", "s_min_i32", "s_min_u32",
                 "s_or_b32", "s_xor_b32", "s_andn2_b32", "s_mul_hi_u32", "s_mul_hi_i32", "s_lshl1_add_u32",
                 "s_lshl2_add_u32", "s_lshl3_add_u32", "s_lshl4_add_u32"]:  # fmt: skip
        clear = "s_mov_b32 s51, 0; s_cmp_eq_u32 s51, 0; "
        yield Case(name, f"{load}{clear}{name} s50, s40, s41{flag}{result}", outputs=3)
    for name in ["s_max_i32", "s_max_u32"]:
        # The model leaves SCC for equal operands to `device`.
        yield Case(name, f"{load}s_mov_b32 s51, 0; {name} s50, s40, s41{flag}{result}", outputs=3,
                   measure=maximum_flag(name == "s_max_i32"),
                   open_bits=lambda _, first: [0, 0, 1 if first[0] == first[1] else 0])  # fmt: skip
    for name in ["s_addc_u32", "s_subb_u32"]:
        for carry in (0, 1):
            yield Case(f"{name}_{carry}", f"{load}s_mov_b32 s51, 0; s_cmp_eq_u32 s51, {1 - carry}; "
                       f"{name} s50, s40, s41{flag}{result}", outputs=3)  # fmt: skip
    for name in ["s_not_b32", "s_abs_i32"]:
        yield Case(name, f"{load}s_mov_b32 s51, 0; {name} s50, s40{flag}{result}", outputs=3)  # fmt: skip
    for name in ["s_bfe_u32", "s_bfe_i32"]:
        for field in ("0x10018", "0x1f0001", "0x5001f", "0x000003"):
            yield Case(f"{name}_{field}", f"{load}s_mov_b32 s51, 0; {name} s50, s40, {field}{flag}{result}",
                       outputs=3)  # fmt: skip
    for name in ["s_lshl_b64", "s_lshr_b64", "s_ashr_i64"]:
        yield Case(name, f"{load}{name} s[50:51], s[40:41], s42{flag}{result}", outputs=3)  # fmt: skip
    for name in ["s_and_saveexec_b64", "s_or_saveexec_b64", "s_andn2_saveexec_b64"]:
        # Lanes that the new mask leaves out keep the zero in v51.
        yield Case(name, f"{load}s_mov_b64 exec, s[42:43]; {name} s[50:51], s[40:41]{flag}; "
                   f"v_mov_b32 v51, 1; s_mov_b64 exec, -1{result}", outputs=4)  # fmt: skip
    yield Case("s_mov_m0", f"{load}s_mov_b32 m0, s40; s_add_u32 m0, s41, m0; s_mov_b32 s50, m0; "
               f"s_mov_b32 s51, 0; s_mov_b32 s52, 0{result}", outputs=3)  # fmt: skip
    for constant in ("0x7fff", "0x8000", "0xffff"):
        yield Case(f"s_mulk_i32_{constant}", f"{load}s_mov_b64 s[50:51], s[40:41]; s_mov_b32 s52, 0; "
                   f"s_mulk_i32 s50, {constant}{result}", outputs=3)  # fmt: skip
    for name in [
        "s_and_b64",
        "s_or_b64",
        "s_andn2_b64",
        "s_xor_b64",
        "s_nor_b64",
        "s_orn2_b64",
    ]:
        yield Case(
            name, f"{load}{name} s[50:51], s[40:41], s[42:43]{flag}{result}", outputs=3
        )
    yield Case(
        "s_not_b64", f"{load}s_not_b64 s[50:51], s[40:41]{flag}{result}", outputs=3
    )
    yield Case("s_ff1_i32_b64", f"{load}s_ff1_i32_b64 s50, s[40:41]; s_ff1_i32_b64 s51, 0; "
               f"s_mov_b32 s52, 0{result}", outputs=3)  # fmt: skip
    for name in ["s_cmp_lg_u32", "s_cmp_gt_i32", "s_cmp_ge_i32", "s_cmp_lt_i32", "s_cmp_eq_u32",
                 "s_bitcmp0_b32", "s_bitcmp1_b32", "s_cmp_le_i32", "s_cmp_gt_u32", "s_cmp_ge_u32",
                 "s_cmp_lt_u32", "s_cmp_le_u32", "s_cmp_eq_i32", "s_cmp_lg_i32"]:  # fmt: skip
        yield Case(name, f"{load}{name} s40, s41; s_cselect_b32 s50, s42, s43; "
                   f"s_cselect_b32 s51, 1, 0; s_mov_b32 s52, 0{result}", outputs=3)  # fmt: skip
    for name in ["s_cmp_eq_u64", "s_cmp_lg_u64"]:
        for other in ("s[42:43]", "s[40:41]", "0"):
            label = re.sub(r"\W+", "_", other).strip("_")
            yield Case(f"{name}_{label}", f"{load}{name} s[40:41], {other}; s_cselect_b32 s50, s42, s43; "
                       f"s_cselect_b32 s51, 1, 0; s_mov_b32 s52, 0{result}", outputs=3)  # fmt: skip
    for kind in ["eq_i32", "lg_i32", "gt_i32", "ge_i32", "lt_i32", "le_i32", "eq_u32", "lg_u32", "gt_u32",
                 "ge_u32", "lt_u32", "le_u32"]:  # fmt: skip
        # The same constant is negative as I32 and 0xfff0 as U32. s50 collects both sides of each.
        parts = [("0xfffffff0", 1), ("0xfff0", 2), ("0x7", 4), ("s40", 8)]
        tests = "".join(f"s_mov_b32 s41, {value}; s_cmpk_{kind} s41, 0xfff0; s_cselect_b32 s42, {bit}, 0; "
                        "s_or_b32 s50, s50, s42; " for value, bit in parts)  # fmt: skip
        yield Case(f"s_cmpk_{kind}", f"{load}s_mov_b32 s50, 0; s_mov_b32 s51, 0; s_mov_b32 s52, 0; "
                   f"{tests}s_nop 0{result}", outputs=3)  # fmt: skip
    yield Case("s_movk_addk", "s_movk_i32 s50, 0x8001; s_mov_b32 s51, 5; s_addk_i32 s51, 0xfffe; "
               f"s_mov_b32 s52, -1{result}", outputs=3)  # fmt: skip


def memory_cases():
    """Lane k holds k, 4k, 8k and 16k in v40 to v43, and distinct 16-bit items in v44 to v47."""
    lane = {"inputs": "lane"}
    yield Case(
        "ds_write_read_b32",
        f"ds_write_b32 v41, v44{WAIT}; ds_read_b32 v48, v41 offset:8{WAIT}",
        **lane,
    )
    yield Case("ds_write2_b32", f"ds_write2_b32 v41, v44, v45 offset1:64{WAIT}; "
               f"ds_read_b32 v48, v41{WAIT}; ds_read_b32 v49, v41 offset:256{WAIT}", outputs=2, **lane)  # fmt: skip
    yield Case("ds_b64", f"ds_write_b64 v42, v[44:45]{WAIT}; ds_read_b64 v[48:49], v42 offset:8{WAIT}; "
               f"ds_read2_b64 v[50:53], v42 offset0:1 offset1:3{WAIT}", outputs=6, **lane)  # fmt: skip
    yield Case("ds_b128", f"ds_write_b128 v43, v[44:47]{WAIT}; ds_read_b128 v[48:51], v43 offset:16{WAIT}",
               outputs=4, **lane)  # fmt: skip
    yield Case("ds_st64", f"ds_write2st64_b64 v42, v[44:45], v[46:47] offset0:1 offset1:2{WAIT}; "
               f"ds_read2st64_b64 v[48:51], v42 offset0:2 offset1:1{WAIT}", outputs=4, **lane)  # fmt: skip
    # Lanes 2k and 2k+1 write the halves of word k.
    yield Case("ds_write_b16_upper", f"v_lshlrev_b32 v50, 1, v40; ds_write_b16_d16_hi v50, v44{WAIT}; "
               f"ds_read_b32 v48, v41{WAIT}; v_mov_b32 v50, 0", **lane)  # fmt: skip
    yield Case(
        "ds_bpermute",
        f"v_xor_b32 v50, 20, v41; ds_bpermute_b32 v48, v50, v44{WAIT}",
        **lane,
    )
    yield Case("buffer_dword", f"buffer_store_dword v44, v41, s[44:47], 0 offen offset:64{WAIT}; "
               f"buffer_load_dword v48, v41, s[44:47], 0 offen offset:68{WAIT}", **lane)  # fmt: skip
    yield Case("buffer_x4", f"buffer_store_dwordx4 v[44:47], v43, s[44:47], 0 offen{WAIT}; "
               f"buffer_load_dwordx4 v[48:51], v43, s[44:47], 0 offen offset:32{WAIT}", outputs=4, **lane)  # fmt: skip
    yield Case("buffer_x2", f"buffer_store_dwordx2 v[44:45], v42, s[44:47], 0 offen offset:768{WAIT}; "
               f"buffer_load_dwordx4 v[48:51], v42, s[44:47], 0 offen offset:760{WAIT}", outputs=4, **lane)  # fmt: skip
    yield Case("s_load", "s_load_dwordx4 s[48:51], s[44:45], 0x20; s_load_dword s52, s[44:45], 0x3fc"
               f"{WAIT}; s_nop 1; v_mov_b32 v48, s48; v_mov_b32 v49, s51; v_mov_b32 v50, s52", outputs=3)  # fmt: skip
    yield Case("ds_read_b64_tr_b16", f"ds_write_b64 v42, v[44:45]{WAIT}; "
               f"ds_read_b64_tr_b16 v[48:49], v42{WAIT}", outputs=2, only="gfx950", measure=transpose, **lane)  # fmt: skip


def d16_halves(inputs, outputs):
    """The other half of the register that a D16 load writes. The manual says that it is preserved. Both devices
    clear it, with SRAM ECC on (`Device.d16Other`)."""
    failures, others = [], Counter()
    for lane, results in zip(inputs, outputs, strict=True):
        for other, before in [
            (results[0] >> 16, lane[1] >> 16),
            (results[1] & 0xFFFF, lane[1] & 0xFFFF),
        ]:
            if other:
                failures.append(f"{before:#06x}: {other:#06x}")
            # A half that was zero before does not tell the two apart.
            if before:
                kind = (
                    "preserved" if other == before else "other" if other else "cleared"
                )
                others[kind] += 1
    return failures, {"other_half_that_was_not_zero": dict(others)}


D16 = {"measure": d16_halves, "open_bits": lambda *_: [0xFFFF0000, 0x0000FFFF]}


def global_add_f32(inputs, outputs):
    """Rounded once. The manual says that denormals are flushed, but both devices keep them (`Device.atomicAdd`)."""
    failures, denormal = [], {"kept": 0, "flushed": 0, "other": 0}
    for lane, [result] in zip(inputs, outputs, strict=True):
        a, b = lane[0], lane[1]
        if not is_finite(a) or not is_finite(b):
            infinities = {word for word in (a, b) if not is_finite(word)}
            wanted = infinities.pop() if len(infinities) == 1 else 0x7FC00000
            if result != wanted and not (is_nan(result) and is_nan(wanted)):
                failures.append(f"{a:#010x} + {b:#010x}: {result:#010x}")
            continue
        total = exact(a) + exact(b)
        rounded = round32(total)
        if is_denormal(a) or is_denormal(b) or 0 < abs(rounded) < Fraction(2) ** -126:
            values = [
                Fraction(0) if is_denormal(word) else exact(word) for word in (a, b)
            ]
            flushed = round32(sum(values))
            if abs(flushed) < Fraction(2) ** -126:
                flushed = Fraction(0)
            value = exact(result) if is_finite(result) else None
            kind = (
                "kept"
                if value == rounded
                else "flushed"
                if value == flushed
                else "other"
            )
            denormal[kind] += 1
            if kind != "kept":
                failures.append(f"denormal {a:#010x} + {b:#010x}: {result:#010x}")
        elif abs(rounded) >= Fraction(2) ** 128:
            if result != (0x7F800000 if rounded > 0 else 0xFF800000):
                failures.append(f"{a:#010x} + {b:#010x}: {result:#010x}")
        elif not is_finite(result) or exact(result) != rounded:
            failures.append(f"{a:#010x} + {b:#010x}: {result:#010x}")
    return failures, {"denormal": denormal}


# v52 holds the lane and v53 four times the lane.
LANE = "v_mbcnt_lo_u32_b32 v52, -1, 0; v_mbcnt_hi_u32_b32 v52, -1, v52; v_lshlrev_b32 v53, 2, v52; "
# v[54:55] holds s[44:45] + v53.
POINTER = "v_add_co_u32 v54, vcc, s44, v53; v_mov_b32 v55, s45; v_addc_co_u32 v55, vcc, 0, v55, vcc; "


def access_cases():
    """8- and 16-bit accesses, global and flat addresses. The inputs v40 and v41 are arbitrary words."""
    for name, factor in [("u8", 1), ("i8", 1), ("u16", 2), ("i16", 2)]:
        yield Case(f"ds_read_{name}", f"{LANE}ds_write_b32 v53, v40{WAIT}; v_mul_u32_u24 v50, {factor}, v52; "
                   f"ds_read_{name} v48, v50{WAIT}")  # fmt: skip
    for name, factor in [("ubyte", 1), ("sbyte", 1), ("ushort", 2), ("sshort", 2)]:
        yield Case(f"buffer_load_{name}",
                   f"{LANE}buffer_store_dword v40, v53, s[44:47], 0 offen{WAIT}; v_mul_u32_u24 v50, {factor}, v52; "
                   f"buffer_load_{name} v48, v50, s[44:47], 0 offen{WAIT}; "
                   f"global_load_{name} v49, v50, s[44:45]{WAIT}", outputs=2)  # fmt: skip
    for name in ["u8", "i8", "u16"]:
        yield Case(f"ds_read_{name}_d16", f"{LANE}ds_write_b32 v53, v40{WAIT}; v_mov_b32 v48, v41; "
                   f"v_mov_b32 v49, v41; ds_read_{name}_d16 v48, v53{WAIT}; ds_read_{name}_d16_hi v49, v53{WAIT}",
                   outputs=2, **D16)  # fmt: skip
    for name in ("ubyte", "short"):
        yield Case(f"global_load_{name}_d16",
                   f"{LANE}global_store_dword v53, v40, s[44:45]{WAIT}; v_mov_b32 v48, v41; v_mov_b32 v49, v41; "
                   f"global_load_{name}_d16 v48, v53, s[44:45]{WAIT}; "
                   f"global_load_{name}_d16_hi v49, v53, s[44:45]{WAIT}", outputs=2, **D16)  # fmt: skip
    for name, factor in [("b8", 1), ("b8_d16_hi", 1), ("b16", 2), ("b16_d16_hi", 2)]:
        yield Case(f"ds_write_{name}", f"{LANE}v_mul_u32_u24 v50, {factor}, v52; ds_write_{name} v50, v40{WAIT}; "
                   f"ds_read_b32 v48, v53{WAIT}")  # fmt: skip
    for name, factor in [
        ("byte", 1),
        ("byte_d16_hi", 1),
        ("short", 2),
        ("short_d16_hi", 2),
    ]:
        yield Case(f"global_store_{name}",
                   f"{LANE}v_mul_u32_u24 v50, {factor}, v52; global_store_{name} v50, v40, s[44:45]{WAIT}; "
                   f"buffer_store_{name} v41, v50, s[44:47], 0 offen offset:512{WAIT}; "
                   f"global_load_dword v48, v53, s[44:45]{WAIT}; "
                   f"global_load_dword v49, v53, s[44:45] offset:512{WAIT}", outputs=2)  # fmt: skip
    yield Case("global_pair", f"{LANE}{POINTER}global_store_dword v[54:55], v40, off offset:4{WAIT}; "
               f"global_load_dwordx3 v[48:50], v[54:55], off offset:4{WAIT}; "
               f"global_load_dword v51, v53, s[44:45] offset:8{WAIT}", outputs=4)  # fmt: skip
    yield Case("global_negative_offset", f"{LANE}{POINTER}global_load_dwordx2 v[48:49], v[54:55], off offset:4{WAIT}; "
               f"v_add_u32 v50, 64, v53; global_load_dword v50, v50, s[44:45] offset:-64{WAIT}", outputs=3)  # fmt: skip
    yield Case("flat_global", f"{LANE}{POINTER}flat_store_dword v[54:55], v40 offset:16{WAIT}; "
               f"flat_load_dwordx2 v[48:49], v[54:55] offset:16{WAIT}", outputs=2)  # fmt: skip
    # The upper half of the aperture address is not an output, because the model leaves it open.
    yield Case("flat_lds", f"{LANE}s_mov_b64 s[50:51], src_shared_base; v_mov_b32 v55, s51; v_mov_b32 v54, v53; "
               f"flat_store_dword v[54:55], v40 offset:8{WAIT}; ds_read_b32 v48, v53 offset:8{WAIT}; "
               f"flat_load_dword v49, v[54:55]{WAIT}; v_mov_b32 v50, s50", outputs=3)  # fmt: skip


def atomic_cases():
    """v48 receives the value before the operation and v49 the value after it."""
    lds = ["add_u32", "sub_u32", "rsub_u32", "inc_u32", "dec_u32", "min_i32", "max_i32", "min_u32",
           "max_u32", "and_b32", "or_b32", "xor_b32", "wrxchg_b32", "add_f32"]  # fmt: skip
    for name in lds:
        operation, kind = name.rsplit("_", 1)
        yield Case(f"ds_{name}", f"{LANE}ds_write_b32 v53, v40{WAIT}; ds_{operation}_rtn_{kind} v48, v53, v41{WAIT}; "
                   f"ds_read_b32 v49, v53{WAIT}", outputs=2, is_float=kind == "f32")  # fmt: skip
    for name in [
        "add",
        "swap",
        "sub",
        "smin",
        "umin",
        "smax",
        "umax",
        "and",
        "or",
        "xor",
        "inc",
        "dec",
    ]:
        yield Case(f"global_atomic_{name}",
                   f"{LANE}global_store_dword v53, v40, s[44:45]{WAIT}; "
                   f"global_atomic_{name} v48, v53, v41, s[44:45] sc0{WAIT}; "
                   f"buffer_load_dword v49, v53, s[44:47], 0 offen{WAIT}", outputs=2)  # fmt: skip
    yield Case("buffer_atomic_add", f"{LANE}v_mov_b32 v48, v41; "
               f"buffer_atomic_add v48, v53, s[44:47], 0 offen sc0{WAIT}; "
               f"buffer_load_dword v49, v53, s[44:47], 0 offen{WAIT}", outputs=2)  # fmt: skip
    # Even lanes compare with the value in memory.
    choose = "v_and_b32 v50, 1, v52; v_cmp_eq_u32 vcc, 0, v50; v_cndmask_b32 v51, v42, v40, vcc; "
    yield Case("ds_cmpst", f"{LANE}{choose}ds_write_b32 v53, v40{WAIT}; ds_cmpst_rtn_b32 v48, v53, v51, v41{WAIT}; "
               f"ds_read_b32 v49, v53{WAIT}", outputs=2)  # fmt: skip
    yield Case("global_atomic_cmpswap",
               f"{LANE}{choose}v_mov_b32 v50, v41; global_store_dword v53, v40, s[44:45]{WAIT}; "
               f"global_atomic_cmpswap v48, v53, v[50:51], s[44:45] sc0{WAIT}; "
               f"global_load_dword v49, v53, s[44:45]{WAIT}", outputs=2)  # fmt: skip
    # All lanes update one word. The sum does not depend on their order.
    yield Case("ds_add_contended", f"v_mov_b32 v50, 0; ds_add_u32 v50, v40 offset:16{WAIT}; "
               f"ds_read_b32 v48, v50 offset:16{WAIT}")  # fmt: skip
    yield Case("global_atomic_add_contended",
               f"v_mov_b32 v50, 0; global_atomic_add v50, v40, s[44:45] offset:16{WAIT}; "
               f"global_load_dword v48, v50, s[44:45] offset:16{WAIT}")  # fmt: skip
    yield Case("flat_atomic_add", f"{LANE}{POINTER}flat_atomic_add v48, v[54:55], v40 sc0{WAIT}; "
               f"flat_load_dword v49, v[54:55]{WAIT}", outputs=2)  # fmt: skip
    yield Case("global_atomic_add_f32",
               f"{LANE}global_store_dword v53, v40, s[44:45]{WAIT}; global_atomic_add_f32 v53, v41, s[44:45]{WAIT}; "
               f"global_load_dword v48, v53, s[44:45]{WAIT}", measure=global_add_f32,
               operand=lambda lane: lane[1:2])  # fmt: skip


def matrix_cases():
    square = matrix(16, 16, 0, 2, 4)
    for kind in ["bf16_small", "bf16"]:
        yield Case(f"v_mfma_16x16x16_{kind}",
                   f"v_mfma_f32_16x16x16_bf16 v[48:51], v[40:41], v[42:43], v[44:47]{SETTLE}",
                   outputs=4, inputs=kind, measure=square)  # fmt: skip
        yield Case(f"v_mfma_32x32x8_{kind}",
                   f"v_mfma_f32_32x32x8_bf16 v[48:63], v[40:41], v[42:43], 1.0{SETTLE}",
                   outputs=16, inputs=kind,
                   measure=matrix(32, 8, 0, 2, Fraction(1)))  # fmt: skip
        yield Case(f"v_mfma_32x32x16_{kind}",
                   f"v_mfma_f32_32x32x16_bf16 v[48:63], v[40:43], v[44:47], 1.0{SETTLE}", outputs=16,
                   inputs=f"{kind}_halves", only="gfx950",
                   measure=matrix(32, 16, 0, 4, Fraction(1)))  # fmt: skip
    # The manual does not say what a destination that overlaps an operand receives.
    move = "; ".join(f"v_mov_b32 v{48 + k}, v{40 + k}" for k in range(8))
    for name, copy in [
        ("factors", "v[40:43]"),
        ("addend", "v[42:45]"),
        ("same", "v[44:47]"),
    ]:
        first = int(copy[2:4])
        results = "; ".join(f"v_mov_b32 v{48 + k}, v{first + k}" for k in range(4))
        yield Case(f"v_mfma_16x16x16_overlap_{name}",
                   f"v_mfma_f32_16x16x16_bf16 {copy}, v[40:41], v[42:43], v[44:47]{SETTLE}; {results}",
                   outputs=4, inputs="bf16_small", measure=square)  # fmt: skip
    yield Case("copy_after_mfma", move, outputs=8)
    for kind in ("spread", "extreme"):
        for shape, a, b in [
            ("16x16x16", "v[40:41]", "v[42:43]"),
            ("32x32x8", "v[40:41]", "v[42:43]"),
        ]:
            size = 4 if shape == "16x16x16" else 16
            addend = "v[44:47]" if size == 4 else "0"
            yield Case(f"v_mfma_{shape}_{kind}",
                       f"v_mfma_f32_{shape}_bf16 v[48:{47 + size}], {a}, {b}, {addend}{SETTLE}",
                       outputs=size, inputs=f"factors_{kind}", is_float=True)  # fmt: skip
    # The other formats. A 32x32 result accumulates into copies of v47.
    products = [("16x16x4_f32", "v40", "v42"), ("32x32x2_f32", "v40", "v42"),
                ("16x16x16_f16", "v[40:41]", "v[42:43]"), ("32x32x8_f16", "v[40:41]", "v[42:43]")]  # fmt: skip
    products += [
        (f"{shape}_{a}_{b}", "v[40:41]", "v[42:43]")
        for shape in ("16x16x32", "32x32x16") for a in ("bf8", "fp8") for b in ("bf8", "fp8")
    ]  # fmt: skip
    for name, a, b in products:
        kind = "fp8" if name[-1] == "8" else name[-3:]
        size = 4 if name.startswith("16x16") else 16
        copies = "; ".join(f"v_mov_b32 v{48 + k}, v47" for k in range(16))
        code = (
            f"v_mfma_f32_{name} v[48:51], {a}, {b}, v[44:47]" if size == 4
            else f"{copies}; s_nop 1; v_mfma_f32_{name} v[48:63], {a}, {b}, v[48:63]"
        )  # fmt: skip
        yield Case(f"v_mfma_{name}", code + SETTLE + "; s_nop 3", outputs=size,
                   inputs=f"matrix_{kind}", is_float=True)  # fmt: skip
    for name, inputs in [("16x16x32_bf16", "factors_spread"), ("16x16x32_f16", "matrix_f16_all"),
                         ("32x32x16_f16", "matrix_f16_all")]:  # fmt: skip
        size = 4 if name.startswith("16x16") else 16
        yield Case(f"v_mfma_{name}",
                   f"v_mfma_f32_{name} v[48:{47 + size}], v[40:43], v[44:47], 1.0{SETTLE}",
                   outputs=size, inputs=inputs, is_float=True, only="gfx950")  # fmt: skip
    # Signed bytes. In the last case every product is 2 ** 14 and the sum leaves the 32 bits of the result.
    for shape, last, only in [("16x16x32", 41, None), ("32x32x16", 41, None),
                              ("16x16x64", 43, "gfx950"), ("32x32x32", 43, "gfx950")]:  # fmt: skip
        size = 4 if shape.startswith("16x16") else 16
        product = (
            f"v_mfma_i32_{shape}_i8 v[48:{47 + size}], v[40:{last}], v[44:{last + 4}]"
        )
        copies = "; ".join(f"v_mov_b32 v{48 + k}, v{40 + k % 8}" for k in range(size))
        yield Case(
            f"v_mfma_{shape}_i8",
            f"{product}, 1{SETTLE}; s_nop 3",
            outputs=size,
            only=only,
        )
        yield Case(f"v_mfma_{shape}_i8_addend", f"{copies}; s_nop 1; {product}, v[48:{47 + size}]{SETTLE}; s_nop 3",
                   outputs=size, only=only)  # fmt: skip
        lowest = "; ".join(f"v_mov_b32 v{register}, 0x80808080" for register in range(40, 48))  # fmt: skip
        largest = "; ".join(f"v_mov_b32 v{48 + k}, 0x7fffffff" for k in range(size))
        yield Case(f"v_mfma_{shape}_i8_carry",
                   f"{lowest}; {largest}; s_nop 1; {product}, v[48:{47 + size}]{SETTLE}; s_nop 3",
                   outputs=size, only=only)  # fmt: skip
    for shape, kind in [("16x16x16", "bf16"), ("16x16x16", "f16"), ("16x16x32", "bf8_bf8")]:  # fmt: skip
        yield Case(f"v_mfma_{shape}_{kind}_order",
                   f"v_mfma_f32_{shape}_{kind} v[48:51], v[40:41], v[42:43], 0{SETTLE}; s_nop 3",
                   outputs=4, inputs=f"order_{kind}", measure=fused_order)  # fmt: skip
    # Products with bits below 2 ** -31, and no addend.
    for shape, size in [("16x16x32", 4), ("32x32x16", 16)]:
        yield Case(f"v_mfma_{shape}_bf8_bf8_tiny",
                   f"v_mfma_f32_{shape}_bf8_bf8 v[48:{47 + size}], v[40:41], v[42:43], 0{SETTLE}; s_nop 3",
                   outputs=size, inputs="tiny_bf8", is_float=True)  # fmt: skip
    clear = "; ".join(f"v_mov_b32 v{register}, 0" for register in range(48, 52))
    product = "v_mfma_f32_16x16x16_bf16 v[48:51], v[40:41], v[42:43], v[44:47]"
    whole = "s_mov_b64 exec, -1"
    for name, low, high in [("no_exec", 0, 0), ("partial_exec", 0xFFFF, 0), ("some_exec", 0x5A3C0FF1, 0x80F0C396)]:  # fmt: skip
        mask = low | high << 32
        # The columns of the result without an active lane.
        idle = sum(
            1 << lane
            for lane in range(LANES)
            if not mask >> lane % 16 & 0x0001000100010001
        )
        zeros = [
            f"s_mov_b32 exec_lo, {lanes & 0xFFFFFFFF:#x}; s_mov_b32 exec_hi, {lanes >> 32:#x}; "
            + "; ".join(f"v_mov_b32 v{register}, 0" for register in registers)
            for lanes, registers in (
                (~mask & 2**64 - 1, (42, 43)),
                (idle, range(48, 52)),
            )
        ]
        yield Case(f"v_mfma_16x16x16_{name}",
                   f"{clear}; s_mov_b32 exec_lo, {low:#x}; s_mov_b32 exec_hi, {high:#x}; s_nop 1; {product}; {whole}; s_nop 15",
                   outputs=4, inputs="bf16_small", measure=masked_product,
                   reference=f"{zeros[0]}; {whole}; s_nop 1; {product}{SETTLE}; {zeros[1]}; {whole}")  # fmt: skip


FLUSH = "s_setreg_imm32_b32 hwreg(HW_REG_MODE, 4, 2), 0; s_nop 3; "
KEEP = "; s_nop 7; s_setreg_imm32_b32 hwreg(HW_REG_MODE, 4, 2), 3; s_nop 3"


def flush_cases():
    """Binary32 denormals flushed, for operations that depend on it and for some that do not."""
    dependent = (
        r"v_(add|sub|mul|max|min|subrev|ldexp|fma|fmac|fmamk|max3|floor|ceil|trunc|rndne)_f32"
        r"(_negated|_normal|_e64_clamp|_clamp|_denormal)?|v_pk_(add|mul|fma)_f32(_select|_constant)?|"
        r"v_cmp_(eq|gt|neq|o|u|lt|le|ge|lg|nge|nlg|ngt|nle|nlt)_f32(_sign)?|"
        r"v_div_(scale|fixup)_f32\w*|v_div_fmas_f32_plain"
    )
    independent = (
        r"v_cvt_(f32_i32|f32_u32|i32_f32|u32_f32|f16_f32|f32_f16|pk_bf16|f32_f64|f64_f32)|global_atomic_add_f32|v_fma_f16|v_pk_f16|v_ldexp_f64|"
        r"v_mfma_(16x16x16_extreme|32x32x8_extreme|16x16x4_f32|32x32x2_f32|16x16x16_f16|16x16x32_fp8_bf8)"
    )
    for group in (vector_cases, convert_cases, wide_cases, open_cases, atomic_cases, matrix_cases, double_cases,
                  double_operation_cases, half_cases):  # fmt: skip
        for case in group():
            if re.fullmatch(f"{dependent}|{independent}", case.name):
                unclear = case.unclear
                if case.name.startswith("v_div"):
                    unclear = denormal_or(case)
                # The measurements of these cases hold with denormals kept.
                measured = (
                    {"measure": bf16_pair_flushed} if "pk_bf16" in case.name else {}
                )
                yield dataclasses.replace(case, name=f"{case.name}_flush", code=FLUSH + case.code + KEEP, unclear=unclear, **measured)  # fmt: skip
    code = "v_mul_f32 v48, v40, v41; v_fma_f32 v49, v40, v41, v42"
    yield Case("v_mul_fma_f32_smallest_flush", FLUSH + code + KEEP, inputs="smallest", outputs=2,
               measure=flushed_products, open_bits=smallest_product)  # fmt: skip


def signaling_half(half):
    return is_half_nan(half) and not half & 0x200


def is_half_nan(half):
    return half & 0x7FFF > 0x7C00


def packed_halves(inputs, outputs):
    """`V_PACK_B32_F16` copies its operands. What it returns for a signaling NaN is left to `Device.nanPack`, which
    gives some NaN."""
    failures, kinds = [], Counter()
    for lane, results in zip(inputs, outputs, strict=True):
        for operand, half in zip((lane[0] & 0xFFFF, lane[1] & 0xFFFF), (results[0] & 0xFFFF, results[0] >> 16), strict=True):  # fmt: skip
            if not signaling_half(operand):
                if half != operand:
                    failures.append(f"{operand:#06x}: {half:#06x}")
                continue
            kinds["copied" if half == operand else "quieted" if half == operand | 0x200 else "other"] += 1  # fmt: skip
            if not is_half_nan(half):
                failures.append(f"{operand:#06x}: {half:#06x} is not a NaN")
    return failures, {"signaling_nan": dict(kinds)}


def signaling_halves(lane, _):
    return [sum(0xFFFF << 16 * k for k in (0, 1) if signaling_half(lane[k] & 0xFFFF))]


def form_cases():
    """Encodings with SDWA, DPP without bound control, VGPR indexing, indexed buffers and offsets from registers."""
    some = "s_mov_b32 exec_lo, 0x5a3c0ff1; s_mov_b32 exec_hi, 0x0ff0c3a5; s_nop 4; "
    every = "; s_mov_b64 exec, -1"
    masks = "row_mask:0xf bank_mask:0xf"
    for control in ["quad_perm:[2,3,0,1]", "quad_perm:[0,0,0,0]", "row_mirror", "row_half_mirror", "row_bcast:15",
                    "row_bcast:31", "row_ror:1", "row_shr:3"]:  # fmt: skip
        name = re.sub(r"\W+", "_", control).strip("_")
        move = f"v_mov_b32_dpp v48, v40 {control} {masks}"
        yield Case(f"v_mov_dpp_keep_{name}", f"v_mov_b32 v48, v41; s_nop 1; {move}")
        yield Case(
            f"v_mov_dpp_keep_{name}_exec",
            f"v_mov_b32 v48, v41; s_nop 1; {some}{move}{every}",
        )
    yield Case(
        "v_mov_dpp_row_mirror_exec",
        f"{some}v_mov_b32_dpp v48, v40 row_mirror {masks} bound_ctrl:1{every}",
    )
    for name in ("add", "subrev"):
        operation = f"v_{name}_f32_dpp v48, v40, v41 quad_perm:[2,2,2,2] {masks}"
        yield Case(
            f"v_{name}_dpp_keep",
            f"v_mov_b32 v48, v42; s_nop 1; {operation}",
            is_float=True,
        )
        yield Case(f"v_{name}_dpp_keep_exec", f"v_mov_b32 v48, v42; s_nop 1; {some}{operation}{every}",
                   is_float=True)  # fmt: skip
        yield Case(f"v_{name}_dpp_keep_flush", f"{FLUSH}v_mov_b32 v48, v42; s_nop 1; {some}{operation}{every}{KEEP}",
                   is_float=True)  # fmt: skip
        if name == "add":
            yield Case(
                "v_add_dpp_flush",
                f"{FLUSH}{some}{operation} bound_ctrl:1{every}{KEEP}",
                is_float=True,
            )
    for name, inputs in [
        ("v_pack_b32_f16", "bits"),
        ("v_pack_b32_f16_nan", "half_nan"),
    ]:
        yield Case(name, "v_pack_b32_f16 v48, v40, v41", inputs=inputs, measure=packed_halves,
                   open_bits=signaling_halves)  # fmt: skip
    mask = "s_mov_b32 s40, 0x5a3c0ff1; s_mov_b32 s41, 0x0ff0c3a5; "
    signs = "v_cndmask_b32_e64 v48, v40, -v41, s[40:41]; v_cndmask_b32_e64 v49, -|v40|, |v41|, s[40:41]"
    for inputs in ("bits", "nan"):
        yield Case(f"v_cndmask_sign_{inputs}", mask + signs, outputs=2, inputs=inputs)
    yield Case("v_cndmask_sign_flush", FLUSH + mask + signs + KEEP, outputs=2)
    mix = "v_fma_mix_f32 v48, v40, v41, v42 op_sel:[1,1,0] op_sel_hi:[1,1,0]; " \
        "v_fma_mix_f32 v49, v40, -v41, v42 op_sel:[0,1,0] op_sel_hi:[1,1,1]; v_fma_mix_f32 v50, v40, v41, -v42"  # fmt: skip
    yield Case("v_fma_mix_f32", mix, outputs=3, is_float=True)
    yield Case("v_fma_mix_f32_flush", FLUSH + mix + KEEP, outputs=3, is_float=True)
    yield Case("v_mul_lo_u16", "v_mul_lo_u16 v48, v40, v41; v_mul_lo_u16_sdwa v49, v40, v41 dst_sel:DWORD "
               "dst_unused:UNUSED_PAD src0_sel:WORD_1 src1_sel:DWORD; v_mul_lo_u16 v50, 0xab, v41", outputs=3)  # fmt: skip
    yield Case("v_sad_u16", "v_sad_u16 v48, v40, v41, v42")
    yield Case("v_cvt_sdwa", "v_cvt_f32_f16_sdwa v48, v40 dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:WORD_1; "
               "v_cvt_f32_u32_sdwa v49, v40 dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:WORD_0; "
               "v_cvt_f32_u32_sdwa v50, v40 dst_sel:DWORD dst_unused:UNUSED_PAD src0_sel:BYTE_2", outputs=3,
               is_float=True)  # fmt: skip
    # Small numbers make equal halves frequent.
    small = "v_and_b32 v52, 0x30003, v40; v_and_b32 v53, 0x30003, v41; "
    kinds = ["lt", "eq", "le", "gt", "ne", "ge"]
    flags = "; s_nop 4; v_cndmask_b32_e64 v48, 0, 1, s[40:41]; v_cndmask_b32_e64 v49, 0, 1, s[42:43]"
    for kind in kinds:
        yield Case(f"v_cmp_{kind}_u16", f"{small}v_cmp_{kind}_u16_e64 s[40:41], v40, v41; "
                   f"v_cmp_{kind}_u16_e64 s[42:43], v52, v53{flags}", outputs=2)  # fmt: skip
    for kind in ("lt", "gt"):
        yield Case(f"v_cmp_{kind}_u16_sdwa", f"{small}{some}v_cmp_{kind}_u16_sdwa s[40:41], v40, v41 src0_sel:BYTE_0 "
                   f"src1_sel:WORD_1; v_cmp_{kind}_u16_sdwa s[42:43], v52, v53 src0_sel:DWORD src1_sel:BYTE_2"
                   f"{every}{flags}", outputs=2)  # fmt: skip
    yield Case("v_cvt_pk_f16_f32", "v_cvt_pk_f16_f32 v48, v40, v41", only="gfx950",
               open_bits=lambda lane, _: [sum(0xFFFF << 16 * k for k in (0, 1) if is_nan(lane[k]))])  # fmt: skip
    yield Case("v_cvt_f32_bf16", "v_cvt_f32_bf16 v48, v40; v_lshrrev_b32 v49, 16, v40; v_cvt_f32_bf16 v49, v49",
               outputs=2, is_float=True, only="gfx950")  # fmt: skip
    yield Case(
        "s_mov_b64_literal",
        "s_mov_b64 s[40:41], 0x80000000; v_mov_b32 v48, s40; v_mov_b32 v49, s41",
        outputs=2,
    )
    yield Case("s_bitset1_b32", "v_readfirstlane_b32 s40, v40; v_readfirstlane_b32 s41, v41; s_mov_b32 s42, 0x100; "
               "s_cmp_eq_u32 s42, 0; s_bitset1_b32 s40, s41; s_bitset1_b32 s42, 0x2f; s_cselect_b32 s43, 1, 0; "
               "v_mov_b32 v48, s40; v_mov_b32 v49, s42; v_mov_b32 v50, s43", outputs=3)  # fmt: skip
    # v44 with index 3 is v47.
    yield Case("v_mov_indexed", "v_mov_b32 v52, v47; s_mov_b32 m0, -1; s_mov_b32 s40, 0xabcd03; "
               "s_set_gpr_idx_on s40, gpr_idx(SRC0); v_mov_b32 v48, v40; v_mov_b32 v49, v44; s_set_gpr_idx_off; "
               "s_mov_b32 s41, m0; v_mov_b32 v50, s41; v_mov_b32 v51, v40; s_mov_b32 m0, -1; v_mov_b32 v52, 0",
               outputs=4)  # fmt: skip
    # Records of 16 bytes. Lanes 48 and up are out of range.
    lane = {"inputs": "lane"}
    records = "s_or_b32 s45, s45, 0x100000; s_mov_b32 s46, 48; "
    yield Case("buffer_idxen", f"{records}buffer_store_dword v44, v40, s[44:47], 0 idxen{WAIT}; "
               f"buffer_load_dwordx4 v[48:51], v40, s[44:47], 0 idxen{WAIT}", outputs=4, **lane)  # fmt: skip
    yield Case("buffer_idxen_x4", f"{records}buffer_store_dwordx4 v[44:47], v40, s[44:47], 0 idxen{WAIT}; "
               f"buffer_load_dword v48, v40, s[44:47], 0 idxen{WAIT}", **lane)  # fmt: skip
    # The low bits of the register are ignored.
    yield Case("s_load_register_offset", "s_mov_b32 s50, 0x23; s_load_dwordx2 s[48:49], s[44:45], s50; "
               f"s_load_dword s52, s[44:45], s50 offset:0x18{WAIT}; s_nop 1; v_mov_b32 v48, s48; v_mov_b32 v49, s49; "
               "v_mov_b32 v50, s52", outputs=3)  # fmt: skip
    # A permutation, and four lanes that send to one. The rest receive nothing.
    yield Case("ds_permute", f"v_xor_b32 v50, 20, v41; ds_permute_b32 v48, v50, v44 offset:4{WAIT}; "
               f"v_and_b32 v50, 0xf0, v41; ds_permute_b32 v49, v50, v44{WAIT}", outputs=2, **lane)  # fmt: skip
    yield Case(
        "ds_permute_exec",
        f"v_and_b32 v50, 0xf0, v41; {some}ds_permute_b32 v48, v50, v44{WAIT}{every}",
        **lane,
    )


def denormal_or(case):
    """Division steps are only modeled for operands and results that are not denormal and not the smallest normal number."""

    def unclear(lane):
        if any(is_denormal(word) for word in lane[:3]) or case.unclear and case.unclear(lane):  # fmt: skip
            return True
        if "fixup" in case.name and lane[0] & 0x7FFFFFFF == 0x00800000:
            return True
        if "fmas" not in case.name or not all(is_finite(word) for word in lane[:3]):
            return False
        a, b, c = (Fraction(to_float(word)) for word in lane[:3])
        return 0 < abs(a * b + c) <= Fraction(2) ** -126

    return unclear


def flushed_products(inputs, outputs):
    """Zero if the product rounded to 24 bits with an unbounded exponent is below 2 ** -126."""
    failures = []
    for index, (lane, seen) in enumerate(zip(inputs, outputs, strict=True)):
        a, b = (Fraction(to_float(word)) for word in lane[:2])
        product = a * b
        limit = Fraction(2) ** -126 - Fraction(2) ** -151
        if any(is_denormal(word) for word in lane[:2]) or abs(product) < limit:
            wanted = (lane[0] ^ lane[1]) & 1 << 31
        else:
            wanted = bits_of(float(round32(product)))
        if list(seen) != [wanted, wanted]:
            failures.append(f"lane {index}: {lane[0]:08x} * {lane[1]:08x}, device {seen[0]:08x} {seen[1]:08x}")  # fmt: skip
    return failures, {}


def smallest_product(lane, _):
    """The model leaves to `Device.tiny` whether a result that rounds to 2 ** -126 becomes zero."""
    product = Fraction(to_float(lane[0])) * Fraction(to_float(lane[1]))
    return [0xFFFFFFFF if abs(round32(product)) == Fraction(2) ** -126 else 0] * 2


def overflow_mode(value):
    return f"s_setreg_imm32_b32 hwreg(HW_REG_MODE, 23, 1), {value}; s_nop 2"


def fp8_open(scaled, clamp, places=((0, 0), (8, 1))):
    """The bits of FP8 results that depend on `device`: the sign of a NaN, and the code of an infinity without a
    scale when `clamp` is set. `places` has the first bit of each code and its operand."""

    def open_bits(lane, _):
        field = lane[2] >> 23 & 0xFF if scaled else 127
        mask = 0
        for bit, word in places:
            if not is_finite(lane[word]) or field == 255:
                infinite = clamp and not scaled and not is_nan(lane[word])
                mask |= (0xFF if infinite else 0x80) << bit
            elif (
                not clamp
                and abs(exact(lane[word])) * Fraction(2) ** (127 - field) >= 464
            ):
                mask |= 0x80 << bit
        return [mask]

    return open_bits


def fp8_specials(high, scaled):
    """The codes that NaNs and infinities of the first operand give. Without a scale all are NaNs."""

    def measure(inputs, outputs):
        failures, seen = [], Counter()
        for lane, [word] in zip(inputs, outputs, strict=True):
            if not is_finite(lane[0]) and not (scaled and lane[2] >> 23 & 0xFF == 255):
                sign = "-" if lane[0] >> 31 else "+"
                kind = "NaN" if is_nan(lane[0]) else "infinity"
                code = word >> 16 * high & 0xFF
                seen[f"{sign}{kind}: {code:#04x}"] += 1
                if not scaled and code not in (0x7F, 0x80, 0xFF):
                    failures.append(f"{lane[0]:#010x}: {code:#04x}")
        return failures, {"codes_of_special_operands": dict(sorted(seen.items()))}

    return measure


def fp8_cases():
    for high in (False, True):
        for clamp in (0, 1):
            suffix = ("_high" if high else "") + ("_ovfl" if clamp else "")
            places = ((16, 0), (24, 1)) if high else ((0, 0), (8, 1))
            start = f"{overflow_mode(clamp)}; v_mov_b32 v48, v47; "
            end = f"; {overflow_mode(0)}"
            yield Case(f"v_cvt_pk_fp8_f32{suffix}",
                       f"{start}v_cvt_pk_fp8_f32 v48, v40, v41{' op_sel:[0,0,1]' if high else ''}{end}",
                       inputs="near_fp8", open_bits=fp8_open(False, clamp, places), measure=fp8_specials(high, False))  # fmt: skip
            yield Case(f"v_cvt_scalef32_pk_fp8_f32{suffix}",
                       f"{start}v_cvt_scalef32_pk_fp8_f32 v48, v40, v41, v42{' op_sel:[0,0,0,1]' if high else ''}{end}",
                       inputs="near_fp8", open_bits=fp8_open(True, clamp, places), measure=fp8_specials(high, True), only="gfx950")  # fmt: skip
    # Both halves right after each other, as the captured kernels have them.
    yield Case("v_cvt_pk_fp8_f32_pair", f"{overflow_mode(1)}; v_cvt_pk_fp8_f32 v48, v40, v41; "
               f"v_cvt_pk_fp8_f32 v48, v41, v40 op_sel:[0,0,1]; {overflow_mode(0)}", inputs="near_fp8",
               open_bits=fp8_open(False, 1, ((0, 0), (8, 1), (16, 1), (24, 0))))  # fmt: skip
    yield Case("v_cvt_pk_bf16_f32_ovfl", f"{overflow_mode(1)}; v_cvt_pk_bf16_f32 v48, v40, v41; {overflow_mode(0)}",
               inputs="near_infinity", only="gfx950", is_bf16=True)  # fmt: skip
    yield Case("v_cvt_pk_f32_fp8", "v_cvt_pk_f32_fp8 v[48:49], v40; v_cvt_pk_f32_fp8_sdwa v[50:51], v40 src0_sel:WORD_1",
               outputs=4, is_float=True)  # fmt: skip
    yield Case("v_cvt_scalef32_pk_f32_fp8", "v_cvt_scalef32_pk_f32_fp8 v[48:49], v40, v42; "
               "v_cvt_scalef32_pk_f32_fp8 v[50:51], v40, v42 op_sel:[1,0,0]; v_cvt_scalef32_pk_f32_fp8 v[52:53], v40, 1.0",
               outputs=6, inputs="near_fp8", is_float=True, only="gfx950")  # fmt: skip
    yield Case("ds_read_b64_tr_b8", f"ds_write_b64 v42, v[44:45]{WAIT}; ds_read_b64_tr_b8 v[48:49], v42{WAIT}",
               outputs=2, only="gfx950", inputs="lane")  # fmt: skip

    # The second factor holds the bytes of the first in another order, the addend comes from the same words.
    setup = (
        "; ".join(
            f"v_alignbit_b32 v{64 + k}, v{40 + k}, v{40 + k}, 8" for k in range(8)
        )
        + "; "
    )
    setup += "; ".join(
        f"v_cvt_f32_i32 v{72 + k}, v{40 + k % 8}; v_mul_f32 v{72 + k}, {(103 - k % 8 * 2) << 23:#x}, v{72 + k}"
        for k in range(16)
    )  # fmt: skip
    # Scales from 2^-7 to 2^8, or any.
    near = "; ".join(
        f"v_and_b32 v{k}, 0x0f0f0f0f, v{k - 42}; v_add_u32 v{k}, 0x78787878, v{k}"
        for k in (88, 89)
    )
    whole = "v_mov_b32 v88, v46; v_mov_b32 v89, v47"
    settle = "; s_nop 15; s_nop 7"
    common = {"inputs": "bytes_fp8", "is_float": True}
    for shape, size, formats in [("16x16x128", 4, ["", " cbsz:1", " blgp:1", " cbsz:1 blgp:1"]), ("32x32x64", 16, ["", " cbsz:1 blgp:1"])]:  # fmt: skip
        dst, c = f"v[48:{47 + size}]", f"v[72:{71 + size}]"
        for form in formats:
            name = "_".join("bf8" if key in form else "fp8" for key in ("cbsz", "blgp"))
            yield Case(f"v_mfma_{shape}_{name}", f"{setup}; s_nop 1; v_mfma_f32_{shape}_f8f6f4 {dst}, v[40:47], v[64:71], {c}{form}{settle}",
                       outputs=size, only="gfx950", **common)  # fmt: skip
        if size == 16:
            copy = "; ".join(f"v_mov_b32 v{48 + k}, v{64 + k}" for k in range(8))
            yield Case(f"v_mfma_{shape}_fp8_fp8_overlap", f"{setup}; {copy}; s_nop 1; v_mfma_f32_{shape}_f8f6f4 {dst}, v[40:47], "
                       f"v[48:55], {c}{settle}", outputs=size, only="gfx950", **common)  # fmt: skip
        for name, scales, controls in [("low", near, " op_sel_hi:[0,0,0]"), ("mixed", near, " op_sel:[1,0,0] op_sel_hi:[0,1,0]"),
                                       ("any", whole, " op_sel:[1,1,0] op_sel_hi:[1,1,0]")]:  # fmt: skip
            if name == "mixed" or size == 4:
                yield Case(f"v_mfma_scale_{shape}_{name}", f"{setup}; {scales}; s_nop 1; v_mfma_scale_f32_{shape}_f8f6f4 {dst}, v[40:47], "
                           f"v[64:71], {c}, v88, v89{controls}{settle}", outputs=size, only="gfx950", **common)  # fmt: skip
    # Results in the range of binary32 do not depend on FP16_OVFL.
    products = [("v_mfma_f32_32x32x64_f8f6f4 v[48:63], v[40:47], v[64:71], v[72:87]", "gfx950"),
                ("v_mfma_scale_f32_16x16x128_f8f6f4 v[48:51], v[40:47], v[64:71], v[72:75], v88, v89 op_sel_hi:[0,0,0]", "gfx950"),
                ("v_mfma_f32_32x32x16_fp8_fp8 v[48:63], v[40:41], v[64:65], v[72:87]", None)]  # fmt: skip
    for code, only in products:
        yield Case(f"{'_'.join(code.split()[0].split('_')[:2])}_{code.split('_f32_')[1].split()[0]}_ovfl{'_scale' if 'scale' in code else ''}",
                   f"{overflow_mode(1)}; {setup}; {near}; s_nop 1; {code}{settle}; {overflow_mode(0)}",
                   outputs=16 if "32x32" in code else 4, only=only, **common)  # fmt: skip


def double_of(low, high):
    return struct.unpack("<d", struct.pack("<II", low, high))[0]


def double_word(rng, spread):
    """The two words of a binary64 number, with special values unless `spread` limits the exponent."""
    if spread or rng.random() < 0.6:
        width = spread or 60
        value = (
            rng.choice([-1, 1]) * rng.uniform(1, 2) * 2.0 ** rng.randint(-width, width)
        )
    else:
        value = rng.choice([0.0, -0.0, math.inf, -math.inf, math.nan, 5e-324, 2.0**-1022, 1.7e308, 1e-310,
                            2.0**-1060, 2.0**127.9, 1e39, 2.0**-140, 2.0**-150, 1.0])  # fmt: skip
    return struct.unpack("<II", struct.pack("<d", value))


def ordinary_double(low, high):
    return 640 <= high >> 20 & 0x7FF <= 1406


def double_division_unclear(lane):
    """Operands of a binary64 division step to which the model gives no result."""
    value, denominator, numerator = (double_of(*lane[k : k + 2]) for k in (0, 2, 4))
    if any(math.isnan(x) or math.isinf(x) or x == 0 for x in (denominator, numerator)):
        return False
    return math.isnan(value) or not (
        ordinary_double(*lane[2:4]) and ordinary_double(*lane[4:6])
    )


def reciprocal64_error(inputs, outputs):
    """The largest error of V_RCP_F64 in units of the last place, for finite operands."""
    worst = Fraction(0)
    for lane, seen in zip(inputs, outputs, strict=True):
        operand, result = double_of(*lane[:2]), double_of(*seen)
        if math.isfinite(operand) and operand and math.isfinite(result) and result:
            wanted = 1 / Fraction(operand)
            unit = Fraction(math.ulp(float(wanted)))
            worst = max(worst, abs(Fraction(result) - wanted) / unit)
    limit = 2**29
    failures = [] if worst <= limit else [f"error of {float(worst)} ULP"]
    return failures, {"largest_error_ulp": float(worst), "documented_ulp": limit}


def root64_error(inputs, outputs):
    """The largest error of V_SQRT_F64 (first result) and V_RSQ_F64 (second), and their special results."""
    worst, special = [Fraction(0), Fraction(0)], Counter()
    failures = []
    for lane, seen in zip(inputs, outputs, strict=True):
        operand = double_of(*lane[:2])
        for k, name in enumerate(("sqrt", "rsq")):
            result = double_of(*seen[2 * k : 2 * k + 2])
            if not (math.isfinite(operand) and operand > 0):
                shown = "nan" if math.isnan(result) else str(result)
                kind = "nan" if math.isnan(operand) else str(operand) if not math.isfinite(operand) or operand == 0 else "negative"  # fmt: skip
                special[f"{name}({kind}) = {shown}"] += 1
                continue
            # The square of an exact root is rational, so compare squares to bound the error.
            root = Fraction(
                math.isqrt(int(Fraction(operand) * 2**2200) << 200), 2**1200
            )
            wanted = root if name == "sqrt" else 1 / root
            unit = Fraction(math.ulp(float(wanted)))
            if not math.isfinite(result):
                failures.append(f"{name}({operand}) = {result}")
                continue
            worst[k] = max(worst[k], abs(Fraction(result) - wanted) / unit)
    limit = 2**29
    failures += [f"error of {float(value)} ULP" for value in worst if value > limit]
    return failures, {"largest_error_ulp": {"sqrt": float(worst[0]), "rsq": float(worst[1])}, "documented_ulp": limit,
                      "special": dict(sorted(special.items()))}  # fmt: skip


def double_operation_cases():
    """Binary64 comparisons, extrema, roots, rounding, scaling and conversions of 32-bit integers."""
    a, b, out = "v[40:41]", "v[42:43]", "v[48:49]"
    pairs = {"inputs": "double_pairs"}
    names = [
        "f",
        "eq",
        "le",
        "gt",
        "lg",
        "ge",
        "o",
        "u",
        "nge",
        "nlg",
        "ngt",
        "nle",
        "neq",
        "nlt",
        "tru",
    ]
    for start in range(0, len(names), 5):
        code = "; ".join(
            f"v_cmp_{name}_f64 vcc, {a}, {b}; v_cndmask_b32_e64 v{48 + k}, 0, 1, vcc"
            for k, name in enumerate(names[start : start + 5])
        )
        yield Case(f"v_cmp_f64_{'_'.join(names[start : start + 5])}", code, outputs=5, **pairs)  # fmt: skip
    yield Case("v_cmp_f64_negated", f"v_cmp_lt_f64_e64 s[50:51], -{a}, {b}; v_cndmask_b32_e64 v48, 0, 1, s[50:51]; "
               f"v_cmp_nge_f64_e64 s[50:51], {a}, -{b}; v_cndmask_b32_e64 v49, 0, 1, s[50:51]; "
               f"v_cmp_ge_f64 vcc, 1.0, {b}; v_cndmask_b32_e64 v50, 0, 1, vcc", outputs=3, **pairs)  # fmt: skip
    yield Case("v_min_max_f64", f"v_min_f64 {out}, {a}, {b}; v_max_f64 v[50:51], {a}, {b}; v_min_f64 v[52:53], -{a}, {b}; "
               f"v_max_f64 v[54:55], {a}, 0", outputs=8, is_double=True, **pairs)  # fmt: skip
    yield Case("v_ldexp_f64", f"v_ldexp_f64 {out}, {a}, v42; v_ldexp_f64 v[50:51], -{a}, 32; v_ldexp_f64 v[52:53], {a}, v43",
               inputs="double_power", outputs=6, is_double=True)  # fmt: skip
    yield Case("v_round_f64", f"v_trunc_f64 {out}, {a}; v_ceil_f64 v[50:51], {a}; v_rndne_f64 v[52:53], {a}; v_floor_f64 v[54:55], {a}; "
               f"v_floor_f64 v[56:57], -{a}", inputs="double_integral", outputs=10, is_double=True)  # fmt: skip
    yield Case("v_cvt_int_f64", f"v_cvt_i32_f64 v48, {a}; v_cvt_u32_f64 v49, {a}; v_cvt_i32_f64 v50, -{a}",
               inputs="double_integral", outputs=3)  # fmt: skip
    yield Case("v_cvt_f64_int", f"v_cvt_f64_i32 {out}, v40; v_cvt_f64_u32 v[50:51], v40; v_cvt_f64_i32 v[52:53], -5", outputs=6)  # fmt: skip
    # The model returns the operand of both, as the default `Device` does.
    yield Case("v_sqrt_rsq_f64", f"v_sqrt_f64 {out}, {a}; v_rsq_f64 v[50:51], {a}", inputs="double", outputs=4, is_double=True,
               operand=lambda lane: lane[:2] * 2, measure=root64_error)  # fmt: skip


def other_half(inputs, outputs):
    """What V_ADD_F16 and similar operations leave in the upper half of their register, which held that of v47."""
    kinds = Counter()
    for lane, seen in zip(inputs, outputs, strict=True):
        for result in seen:
            upper, old = result >> 16, lane[7] >> 16
            if old:
                kinds["kept" if upper == old else "zero" if not upper else "other"] += 1
    return [], {"upper_half": dict(sorted(kinds.items()))}


def half_cases():
    start = "; ".join(f"v_mov_b32 v{k}, v47" for k in range(48, 53))
    common = {"inputs": "halves", "is_halves": True}
    operations = ["add", "sub", "mul", "max", "min"]
    code = "; ".join(
        f"v_{name}_f16 v{48 + k}, v40, v41" for k, name in enumerate(operations)
    )
    yield Case("v_two_f16", f"{start}; {code}", outputs=5, open_bits=lambda lane, _: [0xFFFF0000] * 5,
               measure=other_half, **common)  # fmt: skip
    yield Case("v_two_f16_modifiers", f"{start}; v_add_f16_e64 v48, -v40, v41; v_add_f16 v49, 1.0, v41; v_mul_f16 v50, 0x3555, v41; "
               "v_subrev_f16 v51, v40, v41; v_max_f16_e64 v52, v40, -v41", outputs=5,
               open_bits=lambda lane, _: [0xFFFF0000] * 5, **common)  # fmt: skip
    yield Case("v_fma_f16", f"{start}; v_fma_f16 v48, v40, v41, v42; v_fma_f16 v49, v40, -v41, 1.0; "
               "v_fma_f16 v50, v40, v41, v42 op_sel:[1,0,1,0]; v_fma_f16 v51, v40, v41, v42 op_sel:[0,1,0,1]; s_nop 1",
               outputs=4, **common)  # fmt: skip
    yield Case("v_pk_f16", "v_pk_fma_f16 v48, v40, v41, v42; v_pk_add_f16 v49, v40, v41; v_pk_mul_f16 v50, v40, v41; "
               "v_pk_min_f16 v51, v40, v41; v_pk_max_f16 v52, v40, v41", outputs=5, **common)  # fmt: skip
    yield Case("v_pk_f16_modifiers", "v_pk_fma_f16 v48, v40, v41, v42 op_sel:[1,0,0] op_sel_hi:[0,1,0] neg_lo:[0,0,1] neg_hi:[1,0,0]; "
               "v_pk_add_f16 v49, v40, v41 neg_lo:[0,1] neg_hi:[0,1]; v_pk_max_f16 v50, v40, v41 op_sel:[1,0] op_sel_hi:[0,1]; "
               "v_pk_mul_f16 v51, v40, s46", outputs=4, **common)  # fmt: skip


def bf8_open(target_clamp):
    """The bits of a NaN on gfx950, and with `FP16_OVFL` those of an infinite operand."""

    def open_bits(lane, _):
        words = [lane[0], lane[1]]
        return [
            sum(
                0xFF << 8 * k
                for k, word in enumerate(words)
                if is_nan(word) or target_clamp and word & 0x7FFFFFFF == 0x7F800000
            )
        ]

    return open_bits


def bf8_specials(inputs, outputs):
    """The codes of NaNs and infinities."""
    kinds = Counter()
    for lane, [result] in zip(inputs, outputs, strict=True):
        for k in range(2):
            if not is_finite(lane[k]):
                kind = "nan" if is_nan(lane[k]) else "inf"
                sign = "-" if lane[k] >> 31 else "+"
                kinds[f"{sign}{kind}: {result >> 8 * k & 0xFF:#04x}"] += 1
    return [], {"bf8_codes": dict(sorted(kinds.items()))}


def bf8_cases():
    for clamp in (0, 1):
        yield Case(f"v_cvt_pk_bf8_f32{'_ovfl' if clamp else ''}", f"{overflow_mode(clamp)}; v_mov_b32 v48, v47; "
                   f"v_cvt_pk_bf8_f32 v48, v40, v41; {overflow_mode(0)}", inputs="near_bf8", open_bits=bf8_open(clamp),
                   measure=bf8_specials)  # fmt: skip
    yield Case("v_cvt_pk_bf8_f32_high", "v_mov_b32 v48, v47; v_cvt_pk_bf8_f32 v48, v40, v41 op_sel:[0,0,1]; s_nop 1", inputs="near_bf8",
               open_bits=lambda lane, first: [bf8_open(0)(lane, first)[0] << 16])  # fmt: skip


def wide_atomic_cases():
    """64-bit atomic operations, and the scope bit SC1 of global and buffer ones."""
    yield Case("global_atomic_add_x2", f"{LANE}v_lshlrev_b32 v53, 1, v53; global_store_dwordx2 v53, v[40:41], s[44:45]{WAIT}; "
               f"global_atomic_add_x2 v53, v[42:43], s[44:45]{WAIT}; global_atomic_add_x2 v[48:49], v53, v[44:45], s[44:45] sc0 sc1{WAIT}; "
               f"global_load_dwordx2 v[50:51], v53, s[44:45]{WAIT}", outputs=4)  # fmt: skip
    yield Case("global_atomic_cmpswap_x2", f"{LANE}v_lshlrev_b32 v53, 1, v53; global_store_dwordx2 v53, v[40:41], s[44:45]{WAIT}; "
               "v_mov_b32 v54, v42; v_mov_b32 v55, v43; v_mov_b32 v56, v40; v_and_b32 v57, 1, v44; v_xor_b32 v57, v41, v57; "
               f"global_atomic_cmpswap_x2 v[48:49], v53, v[54:57], s[44:45] sc0 sc1{WAIT}; "
               f"global_load_dwordx2 v[50:51], v53, s[44:45]{WAIT}", outputs=4)  # fmt: skip
    for operation in (
        "swap",
        "sub",
        "smin",
        "umin",
        "smax",
        "umax",
        "and",
        "or",
        "xor",
        "inc",
        "dec",
    ):
        yield Case(f"global_atomic_{operation}_x2", f"{LANE}v_lshlrev_b32 v53, 1, v53; global_store_dwordx2 v53, v[40:41], s[44:45]{WAIT}; "
                   f"global_atomic_{operation}_x2 v[48:49], v53, v[42:43], s[44:45] sc0{WAIT}; "
                   f"global_load_dwordx2 v[50:51], v53, s[44:45]{WAIT}", outputs=4)  # fmt: skip
    yield Case("global_atomic_add_f64", f"{LANE}v_lshlrev_b32 v53, 1, v53; global_store_dwordx2 v53, v[40:41], s[44:45]{WAIT}; "
               f"global_atomic_add_f64 v53, v[42:43], s[44:45]{WAIT}; global_load_dwordx2 v[48:49], v53, s[44:45]{WAIT}",
               inputs="double", outputs=2, is_double=True)  # fmt: skip
    yield Case("atomic_scope_bit", f"{LANE}global_store_dword v53, v40, s[44:45]{WAIT}; global_atomic_add v48, v53, v41, s[44:45] sc0 sc1{WAIT}; "
               f"buffer_atomic_add v42, v53, s[44:47], 0 offen sc1{WAIT}; global_load_dword v49, v53, s[44:45]{WAIT}", outputs=2)  # fmt: skip


def double_cases():
    a, b, c, out = "v[40:41]", "v[42:43]", "v[44:45]", "v[48:49]"
    common = {"inputs": "double", "outputs": 2, "is_double": True}
    yield Case("v_add_f64", f"v_add_f64 {out}, {a}, -{b}", **common)
    yield Case("v_mul_f64", f"v_mul_f64 {out}, {a}, {b}", **common)
    yield Case("v_fma_f64", f"v_fma_f64 {out}, -{a}, {b}, {c}", **common)
    yield Case("v_fma_f64_constant", f"v_fma_f64 {out}, {a}, {b}, 1.0", **common)
    yield Case(
        "v_fmac_f64", f"v_mov_b64 {out}, {c}; v_fmac_f64 {out}, {a}, {b}", **common
    )
    yield Case("v_cvt_f32_f64", f"v_cvt_f32_f64 v48, {a}; v_cvt_f32_f64 v49, {b}", inputs="double",
               outputs=2, is_float=True)  # fmt: skip
    yield Case("v_cvt_f64_f32", f"v_cvt_f64_f32 {out}, v40", outputs=2, is_double=True)
    yield Case("v_cmp_lt_f64", f"v_cmp_lt_f64 vcc, 0, {a}; s_nop 1; v_mov_b32 v48, vcc_lo; v_mov_b32 v49, vcc_hi; "
               f"v_cmp_lt_f64 vcc, {a}, {b}; s_nop 1; v_mov_b32 v50, vcc_lo; v_mov_b32 v51, vcc_hi",
               inputs="double", outputs=4)  # fmt: skip
    yield Case("v_rcp_f64", f"v_rcp_f64 {out}, {a}", inputs="double", outputs=2, is_double=True,
               operand=lambda lane: lane[:2], measure=reciprocal64_error)  # fmt: skip
    yield Case("v_div_scale_f64", f"v_div_scale_f64 {out}, vcc, {b}, {b}, {c}; s_nop 1; v_mov_b32 v50, vcc_lo; "
               "v_mov_b32 v51, vcc_hi", inputs="double_ordinary", outputs=4)  # fmt: skip
    yield Case("v_div_scale_f64_numerator", f"v_div_scale_f64 {out}, vcc, {c}, {b}, {c}",
               inputs="double_ordinary", outputs=2)  # fmt: skip
    yield Case("v_div_fmas_f64", f"s_mov_b64 vcc, 0; s_nop 4; v_div_fmas_f64 {out}, {a}, {b}, {c}",
               inputs="double_ordinary", outputs=2)  # fmt: skip
    yield Case("v_div_fixup_f64", f"v_div_fixup_f64 {out}, {a}, {b}, {c}", unclear=double_division_unclear,
               **common)  # fmt: skip


def packed_bf16_add(inputs, outputs):
    """Memory after BUFFER_ATOMIC_PK_ADD_BF16 or its global form: the sum rounded once with denormals kept."""
    failures, kinds = [], Counter()
    for lane, [result] in zip(inputs, outputs, strict=True):
        for shift in (0, 16):
            a, b, seen = (word >> shift & 0xFFFF for word in (lane[0], lane[1], result))
            words = [a << 16, b << 16]
            if not all(is_finite(word) for word in words):
                kinds["special"] += 1
                continue
            total = sum(exact(word) for word in words)
            step = ulp(total) * 2**16 if total else Fraction(1)
            wanted = round(total / step) * step
            same = is_finite(seen << 16) and exact(seen << 16) == wanted
            tiny = (
                any(is_denormal(word) for word in words)
                or abs(wanted) < Fraction(2) ** -126
            )
            large = abs(wanted) >= Fraction(2) ** 128
            kind = "denormal" if tiny and total else "overflow" if large else "ordinary"
            kinds[f"{kind} {'rounded once' if same else 'other'}"] += 1
            if kind == "ordinary" and not same:
                failures.append(f"{a:#06x} + {b:#06x}: {seen:#06x}")
    return failures, {"bf16_sums": dict(sorted(kinds.items()))}


def transfer_cases():
    lane = {"inputs": "lane"}
    yield Case(
        "buffer_scalar_offset",
        f"s_mov_b32 s50, 32; buffer_store_dword v44, v41, s[44:47], s50 offen{WAIT}; "
        f"buffer_load_dword v48, v41, s[44:47], 0 offen offset:32{WAIT}; "
        f"buffer_load_dwordx4 v[52:55], v41, s[44:47], s50 offen offset:16{WAIT}",
        outputs=8,
        **lane,
    )
    # Byte 1020 is in range by itself, but not with the scalar offset.
    yield Case("buffer_scalar_offset_range", "s_mov_b32 s50, 4; s_sub_u32 s44, s44, s50; s_subb_u32 s45, s45, 0; "
               f"v_mov_b32 v50, 1020; buffer_load_dwordx4 v[48:51], v50, s[44:47], s50 offen{WAIT}",
               outputs=4, **lane)  # fmt: skip
    yield Case("buffer_cache_controls", f"buffer_store_dword v44, v41, s[44:47], 0 offen sc0 nt sc1{WAIT}; "
               f"buffer_wbl2 sc1{WAIT}; buffer_inv sc1{WAIT}; "
               f"buffer_load_dword v48, v41, s[44:47], 0 offen sc0 nt sc1{WAIT}", **lane)  # fmt: skip
    read = f"ds_read_b32 v48, v41{WAIT}; ds_read_b32 v49, v41 offset:256{WAIT}; ds_read_b32 v50, v41 offset:512{WAIT}"
    for name, code in [
        ("dword", "s_mov_b32 m0, 256; s_nop 0; buffer_load_dword v42, s[44:47], 0 offen lds"),
        ("dword_unaligned_m0", "s_mov_b32 m0, 0xff000103; s_nop 0; buffer_load_dword v42, s[44:47], 0 offen lds"),
        ("dword_exec", ("s_mov_b32 exec_lo, 0x5a3c0ff1; s_mov_b32 m0, 256; s_nop 0; "
                       "buffer_load_dword v42, s[44:47], 0 offen lds; s_mov_b64 exec, -1")),
        ("dwordx4", "s_mov_b32 m0, 64; v_lshrrev_b32 v51, 1, v41; s_nop 0; buffer_load_dwordx4 v51, s[44:47], 0 offen lds"),
        ("dword_range", ("s_mov_b32 m0, 0; v_add_u32 v51, 0x3e0, v41; s_nop 0; "
                        "buffer_load_dword v51, s[44:47], 0 offen lds")),
    ]:  # fmt: skip
        yield Case(
            f"buffer_lds_{name}",
            f"{code}{WAIT}; {read}; v_mov_b32 v51, 0",
            outputs=3,
            only="gfx950" if name == "dwordx4" else None,
            **lane,
        )
    store = f"v_mov_b32 v50, 4 ; v_mbcnt_lo_u32_b32 v51, -1, 0; v_mbcnt_hi_u32_b32 v51, -1, v51; v_lshlrev_b32 v51, 2, v51; buffer_store_dword v40, v51, s[44:47], 0 offen{WAIT}; "  # fmt: skip
    load = f"{WAIT}; buffer_load_dword v48, v51, s[44:47], 0 offen{WAIT}"
    yield Case("buffer_atomic_pk_add_bf16", f"{store}buffer_atomic_pk_add_bf16 v41, v51, s[44:47], 0 offen{load}",
               inputs="bf16_sums", measure=packed_bf16_add, operand=lambda lane: lane[1:2], only="gfx950")  # fmt: skip
    address = "v_add_u32 v52, s44, v51; v_mov_b32 v53, s45; "
    yield Case("global_atomic_pk_add_bf16", f"{store}{address}global_atomic_pk_add_bf16 v[52:53], v41, off{load}",
               inputs="bf16_sums", measure=packed_bf16_add, operand=lambda lane: lane[1:2])  # fmt: skip


def overwrite_cases():
    """Loads from global memory into registers that outstanding ones have yet to write. The later values must remain."""
    lane = {"inputs": "lane", "outputs": 4}
    fill = f"buffer_store_dwordx4 v[44:47], v43, s[44:47], 0 offen{WAIT}; "
    through_buffer = "buffer_load_dwordx{} {}, v42, s[44:47], 0 offen offset:{}"
    from_address = "global_load_dwordx{} {}, v42, s[44:45] offset:{}"
    for name, first, second in [
        ("buffer", through_buffer, through_buffer),
        ("global", from_address, from_address),
        ("global_buffer", from_address, through_buffer),
        ("buffer_global", through_buffer, from_address),
    ]:
        loads = [
            first.format(4, "v[48:51]", 32),
            second.format(2, "v[50:51]", 4),
            first.format(3, "v[48:50]", 16),
        ]
        yield Case(f"{name}_overwrite", f"{fill}{'; '.join(loads)}{WAIT}", **lane)
        yield Case(f"{name}_overwrite_lanes", f"{fill}{loads[0]}; s_mov_b64 exec, 0x33333333; {loads[1]}; "
                   f"s_mov_b64 exec, 0x55555555; {loads[2]}; s_mov_b64 exec, -1{WAIT}", **lane)  # fmt: skip
    # The same load for a few lanes at a time, as in a loop over the values of a resource.
    turns = "; ".join(
        f"s_mov_b32 exec_lo, {0x11111111 << k:#x}; s_mov_b32 exec_hi, exec_lo; {through_buffer.format(4, 'v[48:51]', 16 * k)}"
        for k in range(4)
    )
    yield Case(
        "buffer_overwrite_turns", f"{fill}{turns}; s_mov_b64 exec, -1{WAIT}", **lane
    )


def branch_cases():
    """Every conditional branch, taken and not taken. The branch skips the first of two moves."""
    settings = {
        "scc0": ["s_cmp_eq_u32 0, 1", "s_cmp_eq_u32 0, 0"], "scc1": ["s_cmp_eq_u32 0, 0", "s_cmp_eq_u32 0, 1"],
        "vccz": ["s_mov_b64 vcc, 0", "s_mov_b64 vcc, 1"], "vccnz": ["s_mov_b64 vcc, 1", "s_mov_b64 vcc, 0"],
        "execz": ["s_mov_b64 exec, 0", "s_mov_b64 exec, -1"], "execnz": ["s_mov_b64 exec, -1", "s_mov_b64 exec, 0"],
    }  # fmt: skip
    for condition, (taken, passed) in settings.items():
        parts = []
        for index, setting in enumerate((taken, passed)):
            register = f"s{50 + index}"
            parts += [f"s_mov_b32 {register}, 1", setting, "s_nop 4", f"s_cbranch_{condition} 1",
                      f"s_mov_b32 {register}, 2"]  # fmt: skip
        yield Case(f"s_cbranch_{condition}", "; ".join(parts) + "; s_mov_b64 exec, -1; s_nop 4; "
                   "v_mov_b32 v48, s50; v_mov_b32 v49, s51", outputs=2)  # fmt: skip
    yield Case("s_cbranch_loop", "s_mov_b32 s50, 5; s_mov_b32 s51, 0; s_add_u32 s51, s51, s50; s_add_i32 s50, s50, -1; "
               "s_cmp_lg_u32 s50, 0; s_cbranch_scc1 -4; s_branch 1; s_mov_b32 s51, 0; v_mov_b32 v48, s51")  # fmt: skip


def sequence_cases():
    """The instruction sequences of docs/amdgpu/evidence/instr.md, with all lanes, one warp and few lanes active."""
    lane = "v_mbcnt_lo_u32_b32 v58, -1, 0; v_mbcnt_hi_u32_b32 v58, -1, v58; "
    masks = {"all": (-1, -1), "warp": (-1, 0), "sparse": (0x00410012, 0x80000100)}
    results = "s_mov_b64 exec, -1; s_nop 4; "
    for name, (low, high) in masks.items():
        start = (
            "v_and_b32 v59, 3, v40; v_cmp_ne_u32 s[50:51], 0, v59; "
            f"s_mov_b32 exec_lo, {low}; s_mov_b32 exec_hi, {high}; s_nop 4; "
        )
        # A predicate that some lanes have, one that every active lane has and one that none has.
        votes, moves = [], []
        for index, predicate in enumerate(["s[50:51]", "exec", "0"]):
            votes.append(
                f"s_mov_b64 s[52:53], {predicate}; s_and_b64 s[54:55], s[52:53], exec; "
                "s_cselect_b32 s56, -1, 0; s_cmp_eq_u64 s[54:55], exec; s_cselect_b32 s57, -1, 0; "
                "s_and_b64 s[54:55], s[52:53], exec; s_cselect_b32 s58, s57, -1; "
                f"v_writelane_b32 v60, s56, {3 * index}; v_writelane_b32 v60, s57, {3 * index + 1}; "
                f"v_writelane_b32 v60, s58, {3 * index + 2}"
            )
        moves = "v_mov_b32 v48, v60"
        yield Case(f"vote_{name}", f"v_mov_b32 v60, 7; {start}{'; '.join(votes)}; {results}{moves}; v_mov_b32 v60, 0; "
                   "v_mov_b32 v59, 0")  # fmt: skip
        yield Case(f"ballot_{name}", f"{start}s_and_b64 s[52:53], s[50:51], exec; {results}v_mov_b32 v48, s52; "
                   "v_mov_b32 v49, s53; v_mov_b32 v59, 0", outputs=2)  # fmt: skip
        yield Case(f"elect_{name}", f"{lane}{start}v_cmp_lt_u32 vcc, 31, v58; v_mov_b32 v56, exec_lo; "
                   "v_mov_b32 v57, exec_hi; v_cndmask_b32 v56, v56, v57, vcc; v_bfrev_b32 v56, v56; "
                   "v_ffbh_u32 v48, v56; v_and_b32 v57, 31, v58; v_cmp_eq_u32 s[52:53], v48, v57; "
                   f"{results}v_mov_b32 v49, s52; v_mov_b32 v50, s53", outputs=3)  # fmt: skip
        reductions = {"add_u32": 0, "min_i32": 0x7FFFFFFF, "max_u32": 0, "xor_b32": 0}
        for operation, unit in reductions.items():
            scan = "; ".join(
                f"v_readlane_b32 s52, v59, {index}; s_nop 1; v_{operation} v57, s52, v56; "
                f"v_cmp_eq_u32 s[54:55], v58, {index // 32}; s_nop 1; v_cndmask_b32 v56, v56, v57, s[54:55]"
                for index in range(64)
            )
            yield Case(f"redux_{operation}_{name}", f"{lane}v_lshrrev_b32 v58, 5, v58; {start}"
                       f"s_mov_b64 s[56:57], exec; s_mov_b64 exec, -1; v_mov_b32 v59, {unit:#x}; "
                       "s_mov_b64 exec, s[56:57]; s_nop 4; "
                       f"v_mov_b32 v59, v40; v_mov_b32 v56, {unit:#x}; s_nop 1; {scan}; {results}"
                       "v_mov_b32 v48, v56")  # fmt: skip
        for distance, control in [(1, "quad_perm:[1,0,3,2]"), (3, "quad_perm:[3,2,1,0]"), (7, "row_half_mirror"), (8, "row_ror:8")]:  # fmt: skip
            yield Case(f"butterfly_{distance}_{name}",
                       f"{start}v_mov_b32_dpp v48, v40 {control} row_mask:0xf bank_mask:0xf bound_ctrl:1; "
                       "s_mov_b64 exec, -1")  # fmt: skip
        yield Case(f"v_cmp_inactive_{name}", f"s_mov_b64 s[52:53], -1; {start}v_cmp_gt_i32 s[52:53], v40, v41; "
                   f"v_cmp_lt_f32 s[54:55], v40, v41; {results}v_mov_b32 v48, s52; v_mov_b32 v49, s53; "
                   "v_mov_b32 v50, s54; v_mov_b32 v51, s55", outputs=4)  # fmt: skip
    yield Case("src_shared_base", "s_mov_b64 s[50:51], src_shared_base; v_mov_b32 v48, s50; v_mov_b32 v49, s51",
               outputs=2, measure=shared_base, open_bits=lambda *_: [0, 0xFFFFFFFF])  # fmt: skip
    yield Case("brev_b64", "v_mov_b32 v48, v40; v_mov_b32 v49, v41; v_bfrev_b32 v50, v49; v_bfrev_b32 v49, v48; "
               "v_mov_b32 v48, v50", outputs=2)  # fmt: skip
    steps = []
    for source, first in (("v40", 50), ("v41", 54)):
        steps.append(
            f"v_lshrrev_b32 v{first}, 16, {source}; v_and_b32 v{first}, 1, v{first}; "
            f"v_add3_u32 v{first}, {source}, v57, v{first}; v_lshrrev_b32 v{first}, 16, v{first}; "
            f"v_cmp_u_f32 vcc, {source}, {source}; v_mov_b32 v{first + 1}, 0x7fc0; "
            f"v_cndmask_b32 v{first}, v{first}, v{first + 1}, vcc"
        )
    yield Case("round_bf16_integer", "v_mov_b32 v57, 0x7fff; " + "; ".join(steps) + "; "
               "v_lshl_or_b32 v48, v54, 16, v50", inputs="halfway", measure=bf16_pair)  # fmt: skip


def division_code(bits, signed):
    """`start`, `turn` and `finish` of AMDGPU/Lowering/Instr/DivideSpec.lean, with the quotient from v48 and the
    remainder from v52 on."""
    count = max(bits // 32, 1)
    value, rest, divisor, difference = (64 + k * count for k in range(4))
    carry, borrow, sign_a, sign_b = (
        f"s[{first}:{first + 1}]" for first in (48, 50, 52, 54)
    )
    code = []

    def chain(operation, mask, dst, a, b):
        for k in range(count):
            first, second = (0 if x is None else f"v{x + k}" for x in (a, b))
            code.append(
                f"v_{operation}_co_u32_e64 v{dst + k}, {mask}, {first}, {second}, {mask}"
            )
            code.append("s_nop 1")

    def choose(mask, dst, no, yes):
        code.extend(
            f"v_cndmask_b32_e64 v{dst + k}, v{no + k}, v{yes + k}, {mask}"
            for k in range(count)
        )

    def negate(mask, x):
        code.append(f"s_mov_b64 {carry}, 0")
        chain("subb", carry, difference, None, x)
        choose(mask, x, x, difference)

    for k in range(count):
        code += [f"v_mov_b32 v{value + k}, v{40 + k}", f"v_mov_b32 v{divisor + k}, v{44 + k}",
                 f"v_mov_b32 v{rest + k}, 0"]  # fmt: skip
    kind = "i32" if signed else "u32"
    if bits < 32:
        code += [f"v_bfe_{kind} v{x}, v{x}, 0, {bits}" for x in (value, divisor)]
    for mask, x in ((sign_a, value), (sign_b, divisor)):
        code += [f"v_cmp_lt_{kind}_e64 {mask}, v{x + count - 1}, 0", "s_nop 1"]
    negate(sign_a, value)
    negate(sign_b, divisor)
    top = f".Ltop_{kind}_{bits}"
    code += [f"s_mov_b32 s56, {32 * count}", f"{top}:", f"s_mov_b64 {carry}, 0"]
    chain("addc", carry, value, value, value)
    chain("addc", carry, rest, rest, rest)
    code.append(f"s_mov_b64 {borrow}, 0")
    chain("subb", borrow, difference, rest, divisor)
    code += [
        f"s_andn2_b64 {borrow}, {borrow}, {carry}",
        f"s_andn2_b64 {carry}, exec, {borrow}",
    ]
    choose(borrow, rest, difference, rest)
    chain("addc", carry, value, value, None)
    code += ["s_sub_i32 s56, s56, 1", "s_cmp_lg_u32 s56, 0", f"s_cbranch_scc1 {top}",
             f"s_xor_b64 {sign_b}, {sign_a}, {sign_b}"]  # fmt: skip
    for mask, x, dst in ((sign_b, value, 48), (sign_a, rest, 52)):
        negate(mask, x)
        code += [f"v_mov_b32 v{dst + k}, v{x + k}" for k in range(count)]
    return "; ".join(code)


def exact_division(bits, signed):
    """Quotient and remainder rounded toward zero, in integers of Python."""
    count = max(bits // 32, 1)

    def read(words):
        number = sum(word << 32 * k for k, word in enumerate(words[:count])) % 2**bits
        return number - 2**bits if signed and number >> bits - 1 else number

    def measure(inputs, outputs):
        failures, divided = [], 0
        for index, (lane, seen) in enumerate(zip(inputs, outputs, strict=True)):
            x, y = read(lane), read(lane[4:])
            if y == 0 or signed and x == -(2 ** (bits - 1)) and y == -1:
                continue
            divided += 1
            quotient = abs(x) // abs(y) * (1 if (x < 0) == (y < 0) else -1)
            wanted = [quotient, x - quotient * y]
            if [read(seen), read(seen[4:])] != wanted:
                failures.append(
                    f"lane {index}: {x} / {y} gives {read(seen)}, {read(seen[4:])}"
                )
        return failures, {"defined_divisions": divided}

    return measure


def group_loop(body):
    """The loop of AMDGPU/Lowering/Instr/GroupsSpec.lean over the keys in v59."""
    return (
        "s_mov_b64 s[54:55], exec; s_mov_b64 s[52:53], exec; .Lgroup_NAME:; v_readfirstlane_b32 s48, v59; s_nop 1; "
        f"v_cmp_eq_u32_e64 s[50:51], v59, s48; s_mov_b64 exec, s[50:51]; s_nop 4; {body}; "
        "s_mov_b64 exec, s[52:53]; s_andn2_b64 s[52:53], exec, s[50:51]; s_mov_b64 exec, s[52:53]; "
        "s_cbranch_scc1 .Lgroup_NAME; s_mov_b64 exec, s[54:55]; s_nop 4"
    )


def rewritten_store(inputs, outputs):
    """How many lanes stored the new data with the first of two stores. The second one must be right."""
    failures = [f"lane {index}" for index, (lane, seen) in enumerate(zip(inputs, outputs, strict=True))
                if seen[4:] != lane[4:]]  # fmt: skip
    return failures, {
        "first_store_differs": sum(
            seen[:4] != lane[:4] for lane, seen in zip(inputs, outputs, strict=True)
        )
    }


def routine_cases():
    """The loops and longer sequences of docs/amdgpu/evidence/instr.md."""
    for bits in (8, 16, 32, 64, 128):
        for signed in (False, True):
            yield Case(f"divide_{'s' if signed else 'u'}{bits}", division_code(bits, signed), outputs=8,
                       inputs=f"division_{bits}", measure=exact_division(bits, signed))  # fmt: skip
    masks = {"all": (-1, -1), "warp": (-1, 0), "sparse": (0x00410012, 0x80000100)}
    for name, (low, high) in masks.items():
        active = f"s_mov_b32 exec_lo, {low}; s_mov_b32 exec_hi, {high}; s_nop 4; "
        scan = "; ".join(
            f"v_readlane_b32 s42, v60, {index}; s_nop 1; v_add_u32 v62, s42, v61; "
            f"v_cmp_eq_u32 vcc, {index // 32}, v63; s_nop 1; v_cndmask_b32 v61, v61, v62, vcc"
            for index in range(64)
        )
        body = (
            # Ballot, vote.any, the leader and whether the lane is the leader, and a sum.
            "s_and_b64 s[42:43], s[40:41], exec; v_cmp_lt_u32 vcc, 31, v58; v_mov_b32 v56, s42; v_mov_b32 v57, s43; "
            "s_nop 1; v_cndmask_b32 v48, v56, v57, vcc; v_cmp_ne_u32 s[42:43], 0, v48; s_nop 1; "
            "v_cndmask_b32_e64 v49, 0, 1, s[42:43]; v_mov_b32 v56, exec_lo; v_mov_b32 v57, exec_hi; "
            "v_cndmask_b32 v56, v56, v57, vcc; v_bfrev_b32 v56, v56; v_ffbh_u32 v50, v56; v_and_b32 v57, 31, v58; "
            "v_cmp_eq_u32 s[42:43], v50, v57; s_nop 1; v_cndmask_b32_e64 v51, 0, 1, s[42:43]; "
            "s_mov_b64 s[56:57], exec; s_mov_b64 exec, -1; v_mov_b32 v60, 0; s_mov_b64 exec, s[56:57]; s_nop 4; "
            f"v_mov_b32 v60, v40; v_mov_b32 v61, 0; s_nop 1; {scan}; v_mov_b32 v52, v61"
        )
        yield Case(f"group_loop_{name}",
                   "v_mbcnt_lo_u32_b32 v58, -1, 0; v_mbcnt_hi_u32_b32 v58, -1, v58; v_lshrrev_b32 v63, 5, v58; "
                   f"v_and_b32 v59, 3, v42; v_and_b32 v56, 1, v41; v_cmp_eq_u32 s[40:41], 1, v56; {active}"
                   f"{group_loop(body).replace('NAME', name)}; s_mov_b64 exec, -1", outputs=5)  # fmt: skip
        # Two rounds of arrivals at a barrier of 40, whose counter also holds the phase.
        yield Case(f"ds_inc_arrivals_{name}",
                   f"v_mov_b32 v56, 16; v_mov_b32 v57, 79; v_mov_b32 v58, 0; {active}"
                   f"ds_inc_rtn_u32 v49, v56, v57{WAIT}; ds_inc_rtn_u32 v50, v56, v57{WAIT}; s_mov_b64 exec, 1; s_nop 4; "
                   f"ds_add_rtn_u32 v59, v56, v58{WAIT}; v_readfirstlane_b32 s50, v59; s_mov_b64 exec, -1; s_nop 4; "
                   "v_mov_b32 v48, s50", outputs=3)  # fmt: skip
    for name, load, store, read in [
        ("dword", "global_load_dword", "ds_write_b32", "ds_read_b32"),
        ("byte", "global_load_ubyte", "ds_write_b8", "ds_read_u8"),
    ]:
        yield Case(f"copy_or_zero_{name}",
                   f"{LANE}ds_write_b32 v53, v41{WAIT}; global_store_dword v53, v40, s[44:45]{WAIT}; v_and_b32 v59, 7, v42; "
                   f"v_mov_b32 v50, 0; s_mov_b64 s[50:51], exec; v_cmp_lt_u32_e64 s[52:53], 3, v59; "
                   f"s_and_b64 exec, exec, s[52:53]; s_nop 4; {load} v50, v53, s[44:45]; s_mov_b64 exec, s[50:51]{WAIT}; "
                   f"{store} v53, v50{WAIT}; {read} v48, v53{WAIT}; ds_read_b32 v49, v53{WAIT}", outputs=3)  # fmt: skip
    for kind, shift in [("u32", "lshrrev"), ("i32", "ashrrev")]:
        yield Case(f"narrow_arithmetic_{kind[0]}8",
                   f"v_bfe_{kind} v56, v40, 0, 8; v_bfe_{kind} v57, v41, 0, 8; v_mul_lo_u32 v48, v56, v57; "
                   "v_lshrrev_b32 v49, 8, v48; v_add_u32 v50, v56, v57; v_sub_u32 v51, v56, v57; "
                   f"v_min_{kind} v52, v56, v57; v_max_{kind} v53, v56, v57; v_and_b32 v58, 7, v57; "
                   f"v_{shift}_{'b32' if kind == 'u32' else 'i32'} v54, v58, v56; "
                   f"v_cmp_lt_{kind} vcc, v56, v57; s_nop 1; v_cndmask_b32 v55, 0, v42, vcc", outputs=8)  # fmt: skip
    yield Case("v_cvt_f16_f32_near", "; ".join(f"v_cvt_f16_f32 v{48 + k}, v{40 + k}" for k in range(8)),
               outputs=8, inputs="near_f16", is_half=True)  # fmt: skip
    for block in range(8):
        yield Case(f"v_cvt_f32_f16_codes_{block}", "; ".join(
            f"v_lshrrev_b32 v56, 16, v{40 + k}; v_cvt_f32_f16 v{64 + 2 * k}, v{40 + k}; v_cvt_f32_f16 v{65 + 2 * k}, v56"
            for k in range(8)) + "; " + "; ".join(f"v_mov_b32 v{48 + k}, v{64 + k}" for k in range(16)),
            outputs=16, inputs=f"codes_f16_{block}", is_float=True)  # fmt: skip
    for states in (0, 1):
        space = "s_nop 0; " if states else ""
        rewrite = "; ".join(f"v_mov_b32 v{43 - k}, v{47 - k}" for k in range(4))
        yield Case(f"ds_write_b128_rewritten_{states}",
                   f"{LANE}v_lshlrev_b32 v59, 4, v52; ds_write_b128 v59, v[40:43]; {space}{rewrite}; "
                   f"ds_write_b128 v59, v[40:43] offset:1024{WAIT}; ds_read_b128 v[48:51], v59{WAIT}; "
                   f"ds_read_b128 v[52:55], v59 offset:1024{WAIT}", outputs=8,
                   measure=rewritten_store, modeled=states == 1)  # fmt: skip


def shared_base(inputs, outputs):
    """The low word is zero in every lane, and all lanes read the same high word."""
    high = {seen[1] for seen in outputs}
    failures = (
        [] if {seen[0] for seen in outputs} == {0} and len(high) == 1 else ["differs"]
    )
    return failures, {"high_word": sorted(f"{word:#010x}" for word in high)}


def nan_cases():
    """Operands that are mostly NaNs, infinities and zeros. The names end in the operand order."""
    sources = {
        "v_add_f32_a_b": "v_add_f32 v48, v40, v41",
        "v_add_f32_a_negb": "v_add_f32_e64 v48, v40, -v41",
        "v_sub_f32_a_b": "v_sub_f32 v48, v40, v41",
        "v_add_f32_dpp_a_b": "v_add_f32_dpp v48, v40, v41 quad_perm:[0,1,2,3] "
        "row_mask:0xf bank_mask:0xf bound_ctrl:1",
        "v_mul_f32_a_b": "v_mul_f32 v48, v40, v41",
        "v_mul_f32_nega_b": "v_mul_f32_e64 v48, -v40, v41",
        "v_max_f32_a_b": "v_max_f32 v48, v40, v41",
        "v_min_f32_a_b": "v_min_f32 v48, v40, v41",
        "v_fma_f32_a_b_c": "v_fma_f32 v48, v40, v41, v42",
        "v_fma_f32_nega_b_negc": "v_fma_f32 v48, -v40, v41, -v42",
        "v_fmac_f32_a_b_c": "v_mov_b32 v48, v42; v_fmac_f32 v48, v40, v41",
        "v_max3_f32_a_b_c": "v_max3_f32 v48, v40, v41, v42",
        "v_subrev_f32_a_b": "v_subrev_f32 v48, v40, v41",
        "v_ldexp_f32_a": "v_ldexp_f32 v48, v40, 3",
        "v_pk_add_f32_a_b": "v_mov_b32 v50, v40; v_mov_b32 v52, v41; s_nop 1; "
        "v_pk_add_f32 v[48:49], v[50:51], v[52:53]",
        "v_pk_mul_f32_a_b": "v_mov_b32 v50, v40; v_mov_b32 v52, v41; s_nop 1; "
        "v_pk_mul_f32 v[48:49], v[50:51], v[52:53]",
        "v_pk_fma_f32_a_b_c": "v_mov_b32 v50, v40; v_mov_b32 v52, v41; v_mov_b32 v54, v42; s_nop 1; "
        "v_pk_fma_f32 v[48:49], v[50:51], v[52:53], v[54:55]",
        "ds_add_f32_memory_data": f"{LANE}ds_write_b32 v53, v40; ds_add_f32 v53, v41; "
        "ds_read_b32 v48, v53; s_waitcnt lgkmcnt(0)",
    }
    for name, code in sources.items():
        operands = len(re.findall(r"_(?:neg)?[abc](?![a-z0-9])", name)) or 2
        yield Case(f"nan_{name}", code, inputs="nan", is_float=True, operands=operands)
    yield Case("nan_v_cvt_pk_bf16_f32", "v_cvt_pk_bf16_f32 v48, v40, v41", inputs="nan",
               measure=bf16_payloads, is_bf16=True, only="gfx950")  # fmt: skip


def captured_cases():
    """Forms of the captured kernels that the other groups do not have."""
    first = (
        "; ".join(f"v_readfirstlane_b32 s{k}, v{k}" for k in range(40, 44))
        + "; s_nop 1; "
    )
    yield Case("s_cselect_b64", f"{first}s_cmp_lt_u32 s40, s41; s_cselect_b64 s[50:51], s[40:41], s[42:43]; s_nop 1; "
               "v_mov_b32 v48, s50; v_mov_b32 v49, s51", outputs=2)  # fmt: skip
    for count, base in [(2, 48), (8, 48), (16, 60)]:
        moves = "; ".join(f"v_mov_b32 v{48 + k}, s{base + k}" for k in range(count))
        yield Case(f"s_load_x{count}", f"s_load_dwordx{count} s[{base}:{base + count - 1}], s[44:45], 0x24{WAIT}; "
                   f"s_nop 1; {moves}", outputs=count)  # fmt: skip
    yield Case("s_sleep", "v_mov_b32 v48, v40; s_sleep 1; v_add_u32 v48, 1, v48")

    # Scratch memory. The loads of `in_order` follow the stores without a wait.
    for count, name in [(1, "dword"), (2, "dwordx2"), (4, "dwordx4")]:
        data = "v40" if count == 1 else f"v[40:{39 + count}]"
        result = "v48" if count == 1 else f"v[48:{47 + count}]"
        yield Case(f"scratch_{name}", f"scratch_store_{name} off, {data}, off offset:32{WAIT}; "
                   f"scratch_load_{name} {result}, off, off offset:32{WAIT}", outputs=count)  # fmt: skip
    stores = "; ".join(f"scratch_store_dwordx4 off, v[{40 + 4 * (k % 2)}:{43 + 4 * (k % 2)}], off offset:{16 * k}" for k in range(8))  # fmt: skip
    yield Case("scratch_parts", f"{stores}{WAIT}; scratch_load_dwordx4 v[48:51], off, off offset:8{WAIT}; "
               f"scratch_load_dwordx2 v[52:53], off, off offset:60{WAIT}; scratch_load_dword v54, off, off offset:124{WAIT}",
               outputs=7)  # fmt: skip
    yield Case("scratch_in_order", f"{stores}; scratch_load_dwordx4 v[48:51], off, off offset:112; "
               "scratch_store_dword off, v41, off offset:112; scratch_load_dword v54, off, off offset:112; "
               "scratch_store_dwordx2 off, v[42:43], off offset:112; scratch_load_dwordx2 v[52:53], off, off offset:112"
               f"{WAIT}", outputs=7)  # fmt: skip
    # Loads whose destinations earlier loads have yet to write. The later values must remain.
    overwrite = ["scratch_load_dwordx4 v[48:51], off, off offset:112", "scratch_load_dwordx2 v[50:51], off, off offset:8",
                 "scratch_load_dword v50, off, off offset:64"]  # fmt: skip
    yield Case(
        "scratch_overwrite", f"{stores}{WAIT}; {'; '.join(overwrite)}{WAIT}", outputs=4
    )
    yield Case("scratch_overwrite_lanes", f"{stores}{WAIT}; {overwrite[0]}; s_mov_b64 exec, 0x33333333; {overwrite[1]}; "
               f"s_mov_b64 exec, 0x55555555; {overwrite[2]}; s_mov_b64 exec, -1{WAIT}", outputs=4)  # fmt: skip
    repeated = "; ".join(
        f"scratch_load_dwordx4 v[48:51], off, off offset:{4 * k}"
        for k in range(28, -1, -1)
    )
    yield Case("scratch_overwrite_run", f"{stores}; {repeated}; scratch_load_dwordx4 v[48:51], off, off offset:20{WAIT}",
               outputs=4)  # fmt: skip

    lane = {"inputs": "lane"}
    yield Case("ds_read2_b32", f"ds_write2_b64 v42, v[44:45], v[46:47] offset0:1 offset1:70{WAIT}; "
               f"ds_read2_b32 v[48:49], v42 offset0:2 offset1:141{WAIT}; ds_read2st64_b32 v[50:51], v41 offset0:1 offset1:2{WAIT}",
               outputs=4, **lane)  # fmt: skip
    for count in (2, 3):
        yield Case(f"buffer_load_x{count}", f"buffer_load_dwordx{count} v[48:{47 + count}], v41, s[44:47], 0 offen offset:12{WAIT}",
                   outputs=count, **lane)  # fmt: skip
    for count in (2, 3, 4):
        yield Case(f"global_x{count}", f"global_store_dwordx{count} v43, v[44:{43 + count}], s[44:45]{WAIT}; "
                   f"global_load_dwordx4 v[48:51], v43, s[44:45]{WAIT}", outputs=4, **lane)  # fmt: skip
    yield Case("flat_controls", f"{LANE}v_lshlrev_b32 v53, 3, v52; {POINTER}"
               f"flat_store_dwordx2 v[54:55], v[40:41] sc0 sc1{WAIT}; flat_load_dwordx2 v[48:49], v[54:55] sc0 sc1{WAIT}; "
               f"flat_store_dword v[54:55], v42 sc0 sc1{WAIT}; flat_load_dword v50, v[54:55] sc0 sc1{WAIT}; "
               f"flat_store_dword v[54:55], v43 sc1{WAIT}; flat_load_dword v51, v[54:55] sc1{WAIT}", outputs=4)  # fmt: skip
    yield Case("buffer_controls", f"buffer_store_dwordx4 v[44:47], v43, s[44:47], 0 offen nt{WAIT}; "
               f"buffer_load_dwordx4 v[48:51], v43, s[44:47], 0 offen sc0 nt{WAIT}; "
               f"buffer_store_dwordx2 v[46:47], v43, s[44:47], 0 offen nt{WAIT}; "
               f"buffer_load_dwordx4 v[52:55], v43, s[44:47], 0 offen sc0 nt sc1{WAIT}; "
               f"buffer_store_dword v47, v43, s[44:47], 0 offen nt{WAIT}; "
               f"buffer_load_dword v56, v43, s[44:47], 0 offen sc0 nt{WAIT}; "
               f"buffer_load_ushort v57, v43, s[44:47], 0 offen offset:2 sc0 nt{WAIT}", outputs=10, **lane)  # fmt: skip
    yield Case("buffer_lds_dwordx4_controls", "s_mov_b32 m0, 64; v_lshrrev_b32 v51, 1, v41; s_nop 0; "
               f"buffer_load_dwordx4 v51, s[44:47], 0 offen sc0 nt lds{WAIT}; ds_read_b32 v48, v41{WAIT}; "
               f"ds_read_b32 v49, v41 offset:256{WAIT}; v_mov_b32 v51, 0", outputs=2, only="gfx950", **lane)  # fmt: skip
    yield Case("buffer_atomic_add_f32", f"{LANE}buffer_store_dword v40, v53, s[44:47], 0 offen{WAIT}; "
               f"buffer_atomic_add_f32 v41, v53, s[44:47], 0 offen{WAIT}; buffer_load_dword v48, v53, s[44:47], 0 offen{WAIT}",
               measure=global_add_f32, operand=lambda lane: lane[1:2])  # fmt: skip

    yield from overwrite_cases()

    pairs = {"outputs": 2, "is_float": True}
    for label, halves in [("", ""), ("_select", "op_sel_hi:[0,1] ")]:
        yield Case(f"v_pk_add_f32_negated{label}",
                   f"v_pk_add_f32 v[48:49], v[40:41], v[42:43] {halves}neg_lo:[0,1] neg_hi:[0,1]", **pairs)  # fmt: skip
    for label, halves in [("", ""), ("_select", "op_sel_hi:[0,1,1] ")]:
        yield Case(f"v_pk_fma_f32_negated{label}", f"v_pk_fma_f32 v[48:49], v[40:41], v[42:43], v[44:45] "
                   f"{halves}neg_lo:[0,0,1] neg_hi:[0,0,1]", **pairs)  # fmt: skip
    for control in ("row_bcast:15", "row_bcast:31", "row_shr:1", "row_shr:8"):
        yield Case(f"v_add_dpp_{control.replace(':', '')}",
                   f"v_mov_b32 v48, v42; s_nop 1; v_add_f32_dpp v48, v40, v41 {control} row_mask:0xf bank_mask:0xf bound_ctrl:1",
                   is_float=True)  # fmt: skip
    parts = [("v_add_u32", "DWORD", "DWORD", "WORD_0"), ("v_lshlrev_b32", "DWORD", "DWORD", "WORD_0"),
             ("v_lshrrev_b32", "BYTE_1", "DWORD", "DWORD"), ("v_or_b32", "DWORD", "BYTE_0", "DWORD"),
             ("v_sub_u32", "DWORD", "WORD_0", "DWORD"), ("v_sub_u32", "DWORD", "DWORD", "WORD_0"),
             ("v_xor_b32", "DWORD", "DWORD", "WORD_0")]  # fmt: skip
    code = "; ".join(f"{name}_sdwa v{48 + k}, v40, v41 dst_sel:{result} dst_unused:UNUSED_PAD src0_sel:{a} src1_sel:{b}"
                     for k, (name, result, a, b) in enumerate(parts))  # fmt: skip
    yield Case("sdwa_captured", code, outputs=len(parts))


def cases(target):
    groups = [
        nan_cases,
        vector_cases,
        convert_cases,
        wide_cases,
        integer_cases,
        open_cases,
        lane_cases,
        scalar_cases,
        memory_cases,
        access_cases,
        atomic_cases,
        matrix_cases,
        flush_cases,
        form_cases,
        double_cases,
        double_operation_cases,
        half_cases,
        bf8_cases,
        wide_atomic_cases,
        fp8_cases,
        transfer_cases,
        branch_cases,
        sequence_cases,
        routine_cases,
        captured_cases,
    ]
    found = [
        case for group in groups for case in group() if case.only in (None, target)
    ]
    names = [case.name for case in found]
    assert len(set(names)) == len(names)
    return found


def bits_of(value):
    return struct.unpack("<I", struct.pack("<f", value))[0]


def nan_word(rng):
    """A signaling or quiet NaN with random payload, an infinity, a zero or a normal number."""
    sign = rng.getrandbits(1) << 31
    choice = rng.randint(0, 9)
    if choice < 3:
        return sign | 0x7F800000 | rng.randint(1, QUIET - 1)
    if choice < 6:
        return sign | 0x7F800000 | QUIET | rng.getrandbits(22)
    if choice < 8:
        return sign | (0x7F800000 if choice == 6 else 0)
    return sign | rng.randint(90, 160) << 23 | rng.getrandbits(23)


def factor(kind, rng):
    """A BF16 code. `spread` keeps products near 1, `extreme` also reaches both ends of the range."""
    choice = rng.randint(0, 99)
    if kind == "factors_extreme":
        low, high = [(1, 254), (150, 200), (40, 70)][choice % 3]
        if choice < 6:
            return rng.choice([0, 0x8000, rng.randint(1, 0x7F), 0x7F80, 0xFF80, 0x7FC0])
    else:
        low, high = 110, 140
        if choice < 5:
            return rng.choice([0, 0x8000])
    return rng.getrandbits(1) << 15 | rng.randint(low, high) << 7 | rng.getrandbits(7)


def matrix_words(kind, wave, words, rng):
    """Factors around 1 in most waves and any codes in the last one. The addend moves from far below the
    products to far above them from wave to wave."""
    anything = wave == WAVES - 1

    def item(bits, mantissa, low, high):
        exponent_field = rng.randint(low, high) << mantissa
        sign = rng.getrandbits(1) << bits - 1
        return sign | exponent_field | rng.getrandbits(mantissa)

    def word(bits, mantissa, low, high):
        if anything:
            return rng.getrandbits(32)
        return sum(
            item(bits, mantissa, low, high) << shift for shift in range(0, 32, bits)
        )

    if kind == "matrix_fp8":
        # The exponent fields 2 to 13 of FP8 are 4 to 27 for BF8.
        factors = [word(8, 3, 2, 13) for _ in words]
    elif kind == "matrix_f32":
        factors = [word(32, 23, 110, 144) for _ in words]
    else:
        factors = [word(16, 10, 5, 25) for _ in words]
    if kind == "matrix_f16_all":
        return factors
    scale = 127 + 9 * (wave - 3)
    addends = [item(32, 23, scale - 6, scale + 6) for _ in range(4)]
    return factors[:4] + addends


def lane_inputs(kind, wave, lane, rng):
    """The words of v40 to v47."""
    index = wave * LANES + lane
    words = [rng.getrandbits(32) for _ in range(INPUTS)]
    if kind in ("bits", "divide", "divide_numerator") and index < 7 * LANES:
        words = [
            rng.choice([*SPECIAL, rng.getrandbits(32), rng.getrandbits(6)])
            for _ in words
        ]
        words[0] = SPECIAL[index % len(SPECIAL)]
        words[1] = SPECIAL[index // len(SPECIAL) % len(SPECIAL)]
    if kind.startswith("divide"):
        if kind == "divide_normal":
            words = [
                bits_of(rng.uniform(1, 2) * 2.0 ** rng.randint(-20, 20)) for _ in words
            ]
            words[0] = words[1 + lane % 2]
        else:
            words = [words[0], words[0], words[1], *words[3:]]
            if kind == "divide_numerator":
                words[0] = words[2]
    if kind.startswith("double"):
        spread = 100 if kind == "double_ordinary" else 0
        words = [word for _ in range(4) for word in double_word(rng, spread)]
        if rng.random() < 0.2:
            words[4:6] = double_word(rng, 0) if not spread else words[4:6]
    if kind == "half_nan":
        # NaNs of both kinds, infinities and other codes in both halves.
        words = [word | rng.choice([0, 0x7C007C00]) for word in words]
    if kind in ("double_pairs", "double_power", "double_integral"):
        first, second = double_word(rng, 0), double_word(rng, 0)
        if kind == "double_pairs":
            if rng.random() < 0.3:
                second = (first[0], first[1] ^ rng.choice([0, 0, 1 << 31]))
            if rng.random() < 0.15:
                # Signaling NaNs.
                first = (
                    rng.getrandbits(32) | 1,
                    0x7FF00000 | rng.getrandbits(18) | rng.getrandbits(1) << 31,
                )
            if rng.random() < 0.15:
                second = (rng.getrandbits(32) | 1, 0x7FF00000 | rng.getrandbits(18))
            words[:4] = [*first, *second]
        elif kind == "double_power":
            words[:2] = first
            # The model computes the power, so it must stay small.
            powers = [
                0,
                1,
                -1,
                52,
                -52,
                1023,
                -1022,
                -1074,
                2100,
                -2100,
                rng.randint(-1200, 1200),
            ]
            words[2:4] = [rng.choice(powers) % 2**32 for _ in range(2)]
        else:
            value = rng.choice([rng.randint(-9, 9) + rng.choice([0, 0.5, 0.25, 0.75, 2.0**-40]), rng.uniform(-1, 1),
                                2.0**31 + rng.choice([-1.5, -1, -0.5, 0, 1]), -(2.0**31) + rng.choice([-1.5, -1, -0.5, 0, 0.5]),
                                2.0**32 + rng.choice([-1.5, -1, -0.5, 0]), rng.uniform(-(2.0**33), 2.0**33), 2.0**52 + 1, 2.0**53 + 2,
                                2.0**51 + 0.5, 2.0**51 + 1.5, -0.0, -0.5])  # fmt: skip
            words[:2] = (
                first
                if rng.random() < 0.3
                else struct.unpack("<II", struct.pack("<d", value))
            )
    if kind == "halves":
        special = [
            0,
            0x8000,
            1,
            0x8001,
            0x3FF,
            0x400,
            0x3C00,
            0xBC00,
            0x7BFF,
            0xFBFF,
            0x7C00,
            0xFC00,
            0x7E00,
            0x7C01,
            0xFD55,
        ]

        def half():
            if rng.random() < 0.3:
                return rng.choice(special)
            if rng.random() < 0.5:
                return (
                    rng.getrandbits(1) << 15
                    | rng.randint(10, 20) << 10
                    | rng.getrandbits(10)
                )
            return rng.getrandbits(16)

        words[:3] = [half() << 16 | half() for _ in range(3)]
        if rng.random() < 0.15:
            words[1] = words[0] ^ rng.choice([0, 0x80008000])
    if kind == "near_bf8":
        for k in range(2):
            if rng.random() < 0.8:
                middle = (
                    rng.choice([-1, 1])
                    * rng.randint(8, 15)
                    / 8
                    * 2.0 ** rng.randint(-19, 17)
                )
                words[k] = bits_of(middle) + rng.choice(
                    [0, 0, -1, 1, rng.randint(-1 << 20, 1 << 20)]
                )
            elif rng.random() < 0.7:
                words[k] = rng.choice(SPECIAL)
    if kind == "near_fp8":
        # Numbers in and around the range of FP8 that are close to a code or halfway between two.
        for k in range(2):
            if rng.random() < 0.8:
                middle = (
                    rng.choice([-1, 1])
                    * rng.randint(16, 31)
                    / 16
                    * 2.0 ** rng.randint(-13, 10)
                )
                words[k] = bits_of(middle) + rng.choice(
                    [0, 0, -1, 1, rng.randint(-1 << 20, 1 << 20)]
                )
            elif rng.random() < 0.7:
                words[k] = rng.choice(SPECIAL)
        field = rng.choice(
            [0, 1, 254, 255, 127, 127, rng.randint(100, 150), rng.randint(118, 136)]
        )
        words[2] = field << 23 | rng.getrandbits(23) | rng.getrandbits(1) << 31
    if kind == "near_infinity" and rng.random() < 0.8:
        words[:2] = [rng.getrandbits(1) << 31 | rng.choice([0x7F7F7FFF, 0x7F7F8000, 0x7F7F8001, 0x7F7FFFFF, 0x7F800000])
                     for _ in range(2)]  # fmt: skip
    if kind == "bytes_fp8":
        # Finite numbers in FP8 and BF8 of both targets.
        finite = [code for code in range(256) if code & 0x7F < 0x7C and code != 0x80]
        words = [sum(rng.choice(finite) << 8 * k for k in range(4)) for _ in words]
    if kind == "bf16_sums":
        first = rng.getrandbits(32) if rng.random() < 0.1 else None
        words[:2] = [
            rng.getrandbits(1) << 31 | rng.randint(120, 134) << 23 | rng.getrandbits(7) << 16
            | rng.getrandbits(1) << 15 | rng.randint(120, 134) << 7 | rng.getrandbits(7) for _ in range(2)
        ]  # fmt: skip
        words[0] = words[0] if first is None else first
        if rng.random() < 0.1:
            words[1] = rng.getrandbits(32) & 0x81FF81FF
            words[0] &= 0x81FF81FF
    if kind == "halfway":
        # Exactly halfway between BF16 codes, special values and random bits.
        words[:2] = [
            rng.choice(
                [
                    rng.getrandbits(16) << 16 | 0x8000,
                    rng.choice(SPECIAL),
                    rng.getrandbits(32),
                ]
            )
            for _ in range(2)
        ]
    if kind.startswith("division"):
        bits = int(kind.split("_")[1])
        count = max(bits // 32, 1)

        def number(choices):
            wide = rng.getrandbits(rng.randint(1, bits))
            value = rng.choice([wide, *choices]) % 2**bits
            # Bits above the type are arbitrary.
            value |= rng.getrandbits(32) << bits
            return [value >> 32 * k & 0xFFFFFFFF for k in range(count)]

        top = 1 << bits - 1
        words[:count] = number([rng.getrandbits(bits), -1, top, top - 1])
        words[4 : 4 + count] = number(
            [rng.getrandbits(bits), 1, -1, top, top + rng.getrandbits(bits - 1)]
        )
    if kind == "near_f16":
        # Around the middle between two binary16 codes. The last middle is 65520.
        for k in range(INPUTS):
            code = rng.choice(
                [rng.randrange(0x7C00), rng.randrange(0x400), 0x7BFF, 0, 0x3FF]
            )
            step = 2.0 ** (max(code >> 10, 1) - 25)
            low = (code & 0x3FF | (0x400 if code >> 10 else 0)) * step
            words[k] = (
                bits_of(low + step / 2) + rng.choice([-1, 0, 0, 1])
                | rng.getrandbits(1) << 31
            )
            if rng.random() < 0.05:
                words[k] = rng.choice(SPECIAL)
    if kind.startswith("codes_f16"):
        first = 8192 * int(kind.rsplit("_", 1)[1]) + 16 * index
        words = [first + 2 * k | first + 2 * k + 1 << 16 for k in range(INPUTS)]
    if kind == "smallest":
        # Factors near 1 or 1/2, and numbers around the smallest normal one and its double.
        words[0] = rng.choice([0x3F800000, 0xBF800000, 0x3F000000]) + rng.randint(-3, 3)
        words[1] = rng.choice([0x00800000, 0x80800000, 0x01000000]) + rng.randint(-3, 3)
        words[2] = 0x80000000
    if kind == "nan":
        words = [nan_word(rng) for _ in words]
    if kind in ("convert", "half", "clamp"):
        low, high = {"convert": (100, 162), "half": (100, 145), "clamp": (118, 130)}[
            kind
        ]
        words = [
            rng.choice(SPECIAL) if rng.random() < 0.2
            else rng.getrandbits(1) << 31 | rng.randint(low, high) << 23 | rng.getrandbits(23)
            for _ in words
        ]  # fmt: skip
        # Ties of the rounding to integers and to binary16, and every kind of binary16 code.
        words[2] = (
            rng.getrandbits(16) if kind == "half" else bits_of(rng.randint(-99, 99) / 2)
        )
        if kind == "half":
            words[3] = words[3] & 0xFFFFE000 | 0x1000
    if kind == "normal":
        words = [bits_of(rng.uniform(-2, 2) * 2.0 ** rng.randint(-8, 8)) for _ in words]
    if kind == "exponent":
        words[0] = bits_of(rng.uniform(-155, 130))
    if kind == "shift":
        words[1:3] = [rng.randint(-300, 300) & 0xFFFFFFFF if wave % 2 else rng.randint(0, 63),
                      rng.randint(0, 63)]  # fmt: skip
    if kind == "selectors":
        words[2] = sum(rng.randint(0, 15) << 8 * k for k in range(4))
    if kind == "lane":
        words[:4] = [lane, 4 * lane, 8 * lane, 16 * lane]
        # The largest item is 8 * 64 * 8 - 1.
        items = [8 * index + k + 1 for k in range(8)]
        words[4:] = [items[2 * k] | items[2 * k + 1] << 16 for k in range(4)]
    if kind.startswith("factors"):
        words = [
            factor(kind, rng) | factor(kind, rng) << 16
            if k < 4
            else factor(kind, rng) << 16
            for k in range(INPUTS)
        ]
        words[4:] = [word | rng.getrandbits(16) for word in words[4:]]
    if kind.startswith("order"):
        # Row i of A and column j of B hold the factors for k = 0 and 2 in lanes 0 to 15.
        one, small, mantissa, width = {
            "order_bf16": (127 << 7, 115 << 7, 1 << 6, 16),
            "order_f16": (15 << 10, 3 << 10, 1 << 9, 16),
            "order_bf8_bf8": (15 << 2, 3 << 2, 1 << 1, 8),
        }[kind]
        words = [0] * INPUTS
        if lane < 16:
            pair = [one | (small | mantissa) << 2 * width, one | small << 2 * width]
            for first, value in zip((0, 2), pair, strict=True):
                words[first], words[first + 1] = value & 0xFFFFFFFF, value >> 32
    if kind == "tiny_bf8":
        # Exponent fields 0 to 2.
        words = [
            sum(
                (rng.randrange(12) | rng.getrandbits(1) << 7) << 8 * k for k in range(4)
            )
            for _ in words
        ]
    if kind.startswith("matrix"):
        words = matrix_words(kind, wave, words, rng)
    if kind.startswith("bf16"):

        def half():
            if kind.startswith("bf16_small"):
                return bits_of(rng.randint(-8, 8)) >> 16
            return bits_of(rng.uniform(-2, 2) * 2.0 ** rng.randint(-12, 12)) >> 16

        words[:] = [half() | half() << 16 for _ in words]
        small = [bits_of(rng.randint(-100, 100)) for _ in range(4)]
        wide = [bits_of(rng.uniform(-9, 9)) for _ in range(4)]
        if not kind.endswith("halves"):
            words[4:] = small if kind == "bf16_small" else wide
    return words


def wave_inputs(case):
    rng = random.Random(case.name)
    return [
        [lane_inputs(case.inputs, wave, lane, rng) for lane in range(LANES)]
        for wave in range(WAVES)
    ]


def digest(target, selected=None):
    """Identify the codes and inputs of the cases, by default of all cases of the target."""
    selected = cases(target) if selected is None else selected
    content = json.dumps(
        [[case.name, case.code, wave_inputs(case)] for case in selected]
    )
    return hashlib.sha256(content.encode()).hexdigest()


# Device side


def probe_source(target):
    selected = cases(target)
    clobbers = [f"v{k}" for k in range(40, 96)] + [f"s{k}" for k in range(40, 76)]
    clobbers += [f"a{k}" for k in range(4)] + ["vcc", "scc", "memory"]
    lines = [
        "// Generated by tests/amdgpu/isa_hardware.py. Not a library kernel.",
        "#include <hip/hip_runtime.h>",
        "#include <cstdint>",
        "#include <cstdio>",
        "#include <vector>",
        "using Kernel = void (*)(const uint32_t*, uint32_t*, uint32_t*);",
    ]
    for number, case in enumerate(selected):
        zero = [f"v_mov_b32 v{k}, 0" for k in range(48, 64)]
        body = [
            "s_mov_b32 s44, %[low]", "s_mov_b32 s45, %[high]", "s_mov_b32 s46, 1024",
            "s_mov_b32 s47, 0x27000", "global_load_dwordx4 v[40:43], %[in], off",
            "global_load_dwordx4 v[44:47], %[in], off offset:16", *zero, "s_waitcnt vmcnt(0)", "s_nop 15",
            *[part.strip() for part in case.code.split(";")],
            "s_waitcnt vmcnt(0) lgkmcnt(0)", "s_nop 15", "s_mov_b64 exec, -1",
            *[f"global_store_dwordx4 %[out], v[{48 + 4 * k}:{51 + 4 * k}], off offset:{16 * k}" for k in range(4)],
            "s_waitcnt vmcnt(0)",
        ]  # fmt: skip
        text = "\n".join(f'      "{line}\\n"' for line in body)
        # An array on the stack gives the kernel scratch memory from address 0 on.
        stack = (
            "\n  volatile uint32_t stack[64];\n  stack[lane % 64] = 0;"
            if "scratch_" in case.code
            else ""
        )
        lines.append(f"""
// {case.name}
__global__ __launch_bounds__(64) void case_{number}(const uint32_t* input, uint32_t* output,
                                                    uint32_t* memory) {{
  __shared__ uint32_t lds[1024];
  for (uint32_t k = threadIdx.x; k < 1024; k += 64) lds[k] = 0;
  __syncthreads();
  const uint32_t lane = blockIdx.x * 64 + threadIdx.x;{stack}
  // The snippets address LDS from 0.
  if (static_cast<uint32_t>(reinterpret_cast<uintptr_t>(lds)) != 0) __builtin_trap();
  const uint64_t region = reinterpret_cast<uint64_t>(memory + 256 * blockIdx.x);
  asm volatile(
{text}
      :
      : [in] "v"(input + {INPUTS} * lane), [out] "v"(output + {OUTPUTS} * lane),
        [low] "s"(static_cast<uint32_t>(region)), [high] "s"(static_cast<uint32_t>(region >> 32))
      : {", ".join(f'"{name}"' for name in clobbers)});
}}""")
    table = ", ".join(f"case_{number}" for number in range(len(selected)))
    lines.append(f"""
static bool failed(hipError_t error) {{
  if (error) std::fprintf(stderr, "%s\\n", hipGetErrorString(error));
  return error != hipSuccess;
}}

int main() {{
  const Kernel kernels[] = {{{table}}};
  const size_t in_words = {INPUTS * LANES * WAVES}, out_words = {OUTPUTS * LANES * WAVES};
  const size_t region_words = 256 * {WAVES};
  hipDeviceProp_t device;
  if (failed(hipGetDeviceProperties(&device, 0))) return 1;
  std::printf("%s\\n", device.gcnArchName);
  uint32_t *input, *output, *memory;
  if (failed(hipMalloc(&input, 4 * in_words)) || failed(hipMalloc(&output, 4 * out_words)) ||
      failed(hipMalloc(&memory, 4 * region_words)))
    return 1;
  std::vector<uint32_t> in(in_words), out(out_words), region(region_words);
  for (size_t k = 0; k < region_words; ++k) region[k] = 0x1000 + k % 256;
  for (Kernel kernel : kernels) {{
    for (uint32_t& word : in)
      if (std::scanf("%x", &word) != 1) return 1;
    if (failed(hipMemcpy(input, in.data(), 4 * in_words, hipMemcpyHostToDevice)) ||
        failed(hipMemcpy(memory, region.data(), 4 * region_words, hipMemcpyHostToDevice)))
      return 1;
    kernel<<<{WAVES}, 64>>>(input, output, memory);
    if (failed(hipGetLastError()) ||
        failed(hipMemcpy(out.data(), output, 4 * out_words, hipMemcpyDeviceToHost)))
      return 1;
    for (uint32_t word : out) std::printf("%x ", word);
    std::printf("\\n");
  }}
}}
""")
    return "\n".join(lines)


def build(target, directory):
    source = Path(directory) / "isa_probe.hip"
    source.write_text(probe_source(target))
    program = Path(directory) / "isa_probe"
    subprocess.run(
        ["hipcc", "-O1", f"--offload-arch={target}", source, "-o", program], check=True
    )
    return program


def split(words, size):
    return [words[k : k + size] for k in range(0, len(words), size)]


def run(target):
    selected = cases(target)
    inputs = "\n".join(
        " ".join(
            f"{word:x}" for wave in wave_inputs(case) for lane in wave for word in lane
        )
        for case in selected
    )
    with tempfile.TemporaryDirectory(dir="/tmp") as directory:
        program = build(target, directory)
        output = subprocess.run(
            [program], input=inputs, text=True, stdout=subprocess.PIPE, check=True
        )
    device, *rows = output.stdout.splitlines()
    if device.split(":")[0] != target or len(rows) != len(selected):
        raise SystemExit(f"unexpected device or output size: {device}, {len(rows)}")
    results = {}
    for case, row in zip(selected, rows, strict=True):
        lanes = split([int(word, 16) for word in row.split()], OUTPUTS)
        results[case.name] = [lane[: case.outputs] for lane in lanes]
    return {
        "utc": datetime.now(timezone.utc).isoformat(),
        "target": target,
        "target_id": device,
        "cases_sha256": digest(target),
        "results": results,
    }


# Model side


def assemble(target, code):
    text = "\n".join(part.strip() for part in code.split(";"))
    output = subprocess.run(
        [LLVM_MC, "-triple=amdgcn-amd-amdhsa", f"-mcpu={target}", "--show-encoding"],
        input=text, capture_output=True, text=True, check=False,
    )  # fmt: skip
    if output.returncode:
        raise ValueError(output.stderr)
    words, labels, branches = [], {}, []
    for line in output.stdout.splitlines():
        if label := re.match(r"(\S+):$", line.strip()):
            labels[label[1]] = len(words)
        if not (encoding := re.search(r"encoding: \[(.*?)\]", line)):
            continue
        octets = encoding[1].split(",")
        if octets[0] == "A":
            # The low half of a branch to a label is filled in below.
            branches.append((len(words), line.split()[1]))
            octets[:2] = ["0", "0"]
        octets = bytes(int(octet, 16) for octet in octets)
        words += [
            int.from_bytes(octets[k : k + 4], "little")
            for k in range(0, len(octets), 4)
        ]
    for place, label in branches:
        words[place] |= labels[label] - place - 1 & 0xFFFF
    return words


def predict(target, selected=None, words=None, mutant=None, library=None):
    """Outputs of the model as lists of lanes, for the given cases or all of the target. `words` has their assembled
    code, if LLVM should not be asked. `mutant` names a wrong rule of IsaRun.lean, and `library` is a directory of
    compiled modules that replace those of the build."""
    selected = [case for case in selected or cases(target) if case.modeled]
    lines = [target]
    for case in selected:
        code = (
            words[case.name] if words else assemble(target, case.reference or case.code)
        )
        lines.append("case " + " ".join(f"{word:x}" for word in code))
        for wave in wave_inputs(case):
            lines.append(
                "wave " + " ".join(f"{word:x}" for lane in wave for word in lane)
            )
    with tempfile.NamedTemporaryFile("w", suffix=".cases", dir="/tmp") as file:
        file.write("\n".join(lines) + "\n")
        file.flush()
        subprocess.run(
            ["lake", "build", "AMDGPU.Frontend.DecodeMode", "AMDGPU.Semantics.FloatFormat",
             "AMDGPU.Semantics.Accuracy", "AMDGPU.Semantics.Atomic", "AMDGPU.Semantics.WaitStates"],
            cwd=ROOT / "lean", stdout=subprocess.DEVNULL, check=True,
        )  # fmt: skip
        command = f'LEAN_PATH="{library}:$LEAN_PATH" ' if library else ""
        output = subprocess.run(
            ["lake", "env", "sh", "-c", command + 'exec lean --run "$@"', "sh",
             ROOT / "tests/amdgpu/IsaRun.lean", file.name, *([mutant] if mutant else [])],
            cwd=ROOT / "lean", capture_output=True, text=True, check=False,
        )  # fmt: skip
    # A wrapper that queues Lean processes reports its waiting on stderr.
    errors = [line for line in output.stderr.splitlines() if line[:7] != "[guard]"]
    if output.returncode or errors:
        raise SystemExit(output.stderr or output.stdout)
    rows = output.stdout.splitlines()
    results = {}
    for case, waves in zip(selected, split(rows, WAVES), strict=True):
        if errors := [row for row in waves if row.startswith("error")]:
            raise SystemExit(f"{case.name}: {errors[0]}")
        lanes = [
            lane
            for row in waves
            for lane in split([int(word, 16) for word in row.split()], OUTPUTS)
        ]
        results[case.name] = [lane[: case.outputs] for lane in lanes]
    return results


def canonical_doubles(words):
    """The words of binary64 results with one code for every NaN."""
    result = []
    for low, high in zip(words[::2], words[1::2], strict=True):
        nan = (high & 0x7FFFFFFF) << 32 | low > 0x7FF0 << 48
        result += [0, 0x7FF80000] if nan else [low, high]
    return result


def equal_words(case, seen, wanted):
    """Whether two results agree, up to the bits of a NaN where the case has float results."""
    if case.is_double:
        return canonical_doubles(seen) == canonical_doubles(wanted)
    if case.is_bf16:
        seen, wanted = ([word >> shift & 0xFFFF for word in words for shift in (0, 16)] for words in (seen, wanted))  # fmt: skip
    if case.is_halves:
        seen, wanted = ([word >> shift & 0xFFFF for word in words for shift in (0, 16)] for words in (seen, wanted))  # fmt: skip
    return all(
        a == b
        or (case.is_halves and all(0x7C00 < x & 0x7FFF for x in (a, b)))
        or (case.is_float and is_nan(a) and is_nan(b))
        or (case.is_half and all(0x7C00 < x & 0x7FFF and x < 1 << 16 for x in (a, b)))
        or (case.is_bf16 and all(0x7F80 < x & 0x7FFF for x in (a, b)))
        for a, b in zip(seen, wanted, strict=True)
    )


def compare(case, device, model):
    """Failures and measurements of one case. `model` is None where the model has no result for the code."""
    inputs = [lane for wave in wave_inputs(case) for lane in wave]
    failures, measured = case.measure(inputs, device) if case.measure else ([], {})
    if (model is None) == case.modeled:
        raise ValueError(
            f"{case.name}: the result of the model is missing or unexpected"
        )
    if model is None:
        if not case.measure:
            raise ValueError(f"{case.name} checks nothing")
        return failures, {**measured, "compared_with_model": 0}
    counts = Counter()
    if case.operands:
        origins = Counter(
            nan_origin(lane[: case.operands], seen[0])
            for lane, seen in zip(inputs, device, strict=True)
            if is_nan(seen[0])
        )
        measured = {**measured, "nan_results": dict(sorted(origins.items()))}
    for index, (lane, seen, wanted) in enumerate(
        zip(inputs, device, model, strict=True)
    ):
        handed = case.operand(lane) if case.operand else None
        if handed is not None:
            counts["left_to_device"] += 1
            if not equal_words(case, wanted, handed):
                failures.append(f"lane {index}: the model applies the device to {wanted[0]:#010x}, not {handed[0]:#010x}")  # fmt: skip
            continue
        if case.open_bits:
            masks = case.open_bits(lane, inputs[index - index % LANES])
            counts["with_open_bits"] += any(masks)
            seen, wanted = ([word & ~mask for word, mask in zip(words, masks, strict=True)] for words in (seen, wanted))  # fmt: skip
        same = equal_words(case, seen, wanted)
        if case.unclear and case.unclear(lane):
            counts["left_to_device"] += 1
            counts["left_to_device_equal"] += same
            continue
        counts["compared"] += 1
        if not same:
            shown = [
                " ".join(f"{word:08x}" for word in words)
                for words in (lane, seen, wanted)
            ]
            failures.append(
                f"lane {index}: inputs {shown[0]}, device {shown[1]}, model {shown[2]}"
            )
    names = ("left_to_device", "left_to_device_equal", "with_open_bits")
    return failures, {**measured, "compared_with_model": counts["compared"],
                      **{name: counts[name] for name in names if counts[name]}}  # fmt: skip


def accuracy_failures(section):
    """What contradicts `Approximate`, `ApproximateRoot`, `ApproximateInteger` or `DivisionEstimate`."""
    failures = []

    def require(condition, text):
        if not condition:
            failures.append(text)

    names = {f"v_{name}_f32" for name in APPROXIMATE}
    require(
        set(section["operations"]) == names, "the operations are not those of the model"
    )
    examples = {
        "v_exp_f32": EXP,
        "v_log_f32": LOG,
        "v_rcp_f32": RCP,
        "v_sqrt_f32": SQRT,
        "v_rsq_f32": RSQ,
    }
    for name, row in section["operations"].items():
        error = row["error_from_exact_ulp"]
        require(
            -1 <= error["lowest"] <= error["highest"] <= 1, f"{name}: more than 1 ULP"
        )
        require(row["normal_operands_and_results"] > 0, f"{name}: no operands")
        require(
            row["unexpected"]["count"] == 0,
            f"{name}: unexpected result at {row['unexpected']['at']}",
        )
        for group, count, good in [
            ("denormal_operands", 2 * (2**23 - 1), "same_as_zero"),
            ("nan_operands", 2 * (2**23 - 1), "nan"),
        ]:
            require(
                row[group]["count"] == row[group][good] == count, f"{name}: {group}"
            )
        negative = (
            254 * 2**23 if name in ("v_log_f32", "v_sqrt_f32", "v_rsq_f32") else 0
        )
        require(
            row["negative_operands"] == {"count": negative, "nan": negative},
            f"{name}: negative operands",
        )
        tiny = row["result_below_normal_range"]
        require(
            tiny["zero"] + tiny["nonzero"] == tiny["operands"], f"{name}: tiny results"
        )
        if name in examples:
            inputs = [[int(bits, 16)] for bits in row["results"]]
            outputs = [[int(bits, 16)] for bits in row["results"].values()]
            found, _ = examples[name](inputs, outputs)
            failures += [f"{name}: {failure}" for failure in found]
    estimate = section["unsigned_division_estimate"]
    require(estimate["divisors"] == 2**32 - 1, "not every divisor was tried")
    require(estimate["largest_product_minus_2^32"] < 0, "an estimate is too large")
    require(
        estimate["largest_2^32_minus_product_minus_divisor"] <= 2**11,
        "an estimate is too small",
    )
    return failures


def launch_failures(section):
    """What contradicts the initial registers of Lowering/Launch.lean or the MODE of an accepted descriptor."""
    failures = [
        text for dispatch in section["dispatches"] for text in dispatch["failures"]
    ]
    shapes = [
        [private, list(grid), list(items)]
        for private in (0, isa_launch.PRIVATE)
        for grid, items in isa_launch.SHAPES
    ]
    if [
        [row["private_bytes"], row["workgroups"], row["work_items"]]
        for row in section["dispatches"]
    ] != shapes:
        failures.append("the dispatches are not those of isa_launch.py")
    for row in section["dispatches"]:
        if row["waves"] != math.prod(row["workgroups"]) * -(
            -math.prod(row["work_items"]) // LANES
        ):
            failures.append(f"{row['waves']} waves for {row['work_items']}")
    if section["mode_register"] != [f"{isa_launch.MODE:#010x}"]:
        failures.append(f"MODE at entry is {section['mode_register']}")
    waves = sum(row["waves"] for row in section["dispatches"] if row["private_bytes"])
    if section["flat_scratch"]["waves"] != waves:
        failures.append("FLAT_SCRATCH was not read in every wave")
    # Every lane reads the index of the packet, which the host knows.
    numbered = section["dispatch_id"]["dispatches"]
    if [row["lanes"] for row in numbered] != [64 * n for n in isa_launch.NUMBERED]:
        failures.append("the numbered dispatches are not those of isa_launch.py")
    if len({row["id"] for row in numbered}) != len(numbered) or any(
        row["wrong_lanes"] for row in numbered
    ):
        failures.append("a lane did not read the ID of its dispatch")
    return failures


def dispatch_id_case(section):
    """The numbered dispatches of isa_launch.py as a case, so that a contract can name it. It adds up the lanes that read another ID."""
    numbered = section["dispatch_id"]["dispatches"]
    repeated = len(numbered) - len({row["id"] for row in numbered})
    missing = [64 * n for n in isa_launch.NUMBERED] != [
        row["lanes"] for row in numbered
    ]
    return {
        "probe": "isa_launch.py", "dispatches": len(numbered), "lanes": sum(row["lanes"] for row in numbered),
        "outputs_sha256": result_digest(numbered),
        "failure_count": sum(row["wrong_lanes"] for row in numbered) + repeated + missing,
    }  # fmt: skip


def waves_failures(section):
    """What contradicts the barrier and counter rules of the machine."""
    # Reports from before the cases `turns`, `claims` and `fresh` lack them.
    names = ["barrier", "counter", "poll"]
    names += [name for name in ("turns", "claims", "fresh") if name in section]
    failures = [name for name in names if section[name]["errors"]]
    barrier = section["barrier"]
    if barrier["waves_per_stage"] != barrier["expected_waves"] or section["rounds"] < 1:
        failures.append("waves are missing at a stage")
    return failures


SECTIONS = {
    "accuracy": accuracy_failures,
    "launch": launch_failures,
    "waves": waves_failures,
}


def result_digest(outputs):
    return hashlib.sha256(json.dumps(outputs).encode()).hexdigest()


def check(raw):
    target = raw["target"]
    if raw["cases_sha256"] != digest(target):
        raise SystemExit("the raw results belong to other cases")
    model = predict(target)
    report = {key: raw[key] for key in ("utc", "target", "target_id", "cases_sha256")}
    report["raw_sha256"] = result_digest(raw["results"])
    report["cases"] = {}
    for case in cases(target):
        outputs = raw["results"][case.name]
        failures, measured = compare(case, outputs, model.get(case.name))
        report["cases"][case.name] = {
            "code": case.code, "lanes": LANES * WAVES, "outputs_sha256": result_digest(outputs),
            "failure_count": len(failures), "failures": failures[:8], **measured,
        }  # fmt: skip
    return report


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawTextHelpFormatter
    )
    commands = parser.add_subparsers(dest="command", required=True)
    for name in ("run", "build", "predict"):
        command = commands.add_parser(name)
        command.add_argument("--target", choices=("gfx942", "gfx950"), required=True)
        if name == "run":
            command.add_argument("--output", type=Path, required=True)
    command = commands.add_parser("check")
    command.add_argument("raw", type=Path)
    for name in SECTIONS:
        command.add_argument(
            f"--{name}", type=Path, required=True, help=f"output of isa_{name}.py"
        )
    command.add_argument("--output", type=Path, required=True)
    arguments = parser.parse_args()
    if arguments.command == "build":
        with tempfile.TemporaryDirectory(dir="/tmp") as directory:
            build(arguments.target, directory)
        print(f"{len(cases(arguments.target))} cases compile for {arguments.target}")
    elif arguments.command == "predict":
        print(
            f"the model evaluates {len(predict(arguments.target))} cases for {arguments.target}"
        )
    elif arguments.command == "run":
        arguments.output.write_text(json.dumps(run(arguments.target)) + "\n")
    else:
        report = check(json.loads(arguments.raw.read_text()))
        report["failed_sections"] = {}
        for name, find in SECTIONS.items():
            path = getattr(arguments, name)
            report[name] = json.loads(path.read_text())
            if report[name]["target_id"] != report["target_id"]:
                raise SystemExit(f"{path} belongs to another target")
            if failures := find(report[name]):
                report["failed_sections"][name] = failures
        report["cases"]["dispatch_id"] = dispatch_id_case(report["launch"])
        report["failed_cases"] = [
            name for name, row in report["cases"].items() if row["failure_count"]
        ]
        # `scripts/lint/coverage.py` only accepts a cited report without failures.
        report["failures"] = report["failed_cases"] + [
            f"{name}: {text}"
            for name, texts in report["failed_sections"].items()
            for text in texts
        ]
        arguments.output.write_text(json.dumps(report, indent=2) + "\n")
        print(f"{len(report['cases'])} cases, failures: {report['failures']}")
        raise SystemExit(bool(report["failures"]))


if __name__ == "__main__":
    main()
