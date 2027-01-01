#!/usr/bin/env python3
"""Compare the Lean decoder with llvm-objdump, instruction by instruction.

The expected instruction is built from the disassembly text alone. The Lean decoder only sees the
code words, so an error in one of them shows as a difference. A `disassembly.txt` beside the code
object, as in the captures, is used if there is one, because the installed LLVM may not know the
target. Its code words must match .text. Wait states are checked as well. `--inventory` lists the
opcodes and modifiers instead.
"""

import argparse
import collections
import os
import pathlib
import re
import struct
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parents[2]
LLVM = pathlib.Path(os.environ.get("ROCM_PATH", "/opt/rocm")) / "llvm/bin"
LINE = re.compile(r"^\s+(\S.*?)\s*// ([0-9A-F]+):((?: [0-9A-F]{8})+)")
ACCUMULATOR, SCRATCH = 256, 512
NAMED = {
    "vcc": 106,
    "vcc_lo": 106,
    "vcc_hi": 107,
    "m0": 124,
    "exec": 126,
    "exec_lo": 126,
    "exec_hi": 127,
}
FLOATS = {
    "0.5": 0x3F000000, "-0.5": 0xBF000000, "1.0": 0x3F800000, "-1.0": 0xBF800000,
    "2.0": 0x40000000, "-2.0": 0xC0000000, "4.0": 0x40800000, "-4.0": 0xC0800000,
    "0.15915494": 0x3E22F983,
}  # fmt: skip


def disassemble(code_object):
    """(word offset, words, text) of every instruction in .text."""
    captured = pathlib.Path(code_object).with_name("disassembly.txt")
    if captured.exists():
        text = captured.read_text()
    else:
        text = subprocess.run(
            [LLVM / "llvm-objdump", "-d", code_object],
            check=True,
            capture_output=True,
            text=True,
        ).stdout
    rows = []
    for line in text.splitlines():
        if match := LINE.match(line):
            words = [int(word, 16) for word in match[3].split()]
            rows.append((int(match[2], 16) // 4, words, match[1]))
    start = rows[0][0]
    rows = [(offset - start, words, text) for offset, words, text in rows]
    expected = 0
    for offset, words, _ in rows:
        if offset != expected:
            raise ValueError(f"disassembly skips words before {offset}")
        expected = offset + len(words)
    return rows


def text_section(code_object):
    with tempfile.TemporaryDirectory() as directory:
        section = pathlib.Path(directory) / "text"
        subprocess.run(
            [
                LLVM / "llvm-objcopy",
                "-O",
                "binary",
                "--only-section=.text",
                code_object,
                section,
            ],
            check=True,
        )
        data = section.read_bytes()
    return [int.from_bytes(data[k : k + 4], "little") for k in range(0, len(data), 4)]


def target_of(code_object):
    header = pathlib.Path(code_object).read_bytes()[:52]
    return {0x4F: "gfx950", 0x4C: "gfx942"}[header[48]]


# Constructors in the form Lean prints them.


def app(name, *arguments):
    return " ".join([f"AMDGPU.{name}", *map(str, arguments)])


def sub(name, *arguments):
    return f"({app(name, *arguments)})"


def bits(value, width=32):
    return f"0x{value % 2**width:0{width // 4}x}#{width}"


def record(**fields):
    return "{ " + ", ".join(f"{key} := {value}" for key, value in fields.items()) + " }"


def boolean(value):
    return "true" if value else "false"


def register(text):
    """(class, first index) of a register or tuple."""
    text = text.strip()
    if text in NAMED:
        return "s", NAMED[text]
    match = re.fullmatch(r"([vsa])(?:(\d+)|\[(\d+):\d+\])", text)
    return (match[1], int(match[2] or match[3])) if match else None


def vector(text):
    kind, index = register(text)
    if kind == "s":
        raise ValueError(f"{text} is not a vector register")
    return index + (ACCUMULATOR if kind == "a" else 0)


def scalar(text):
    kind, index = register(text)
    if kind != "s":
        raise ValueError(f"{text} is not a scalar register")
    return index


def constant(text, width=32):
    text = text.strip()
    if text in FLOATS:
        if width != 32:
            raise ValueError("64-bit float constant")
        return FLOATS[text]
    return int(text, 0) % 2**width


def ssrc(text):
    if register(text):
        return sub("SSrc.reg", scalar(text))
    return sub("SSrc.lit", bits(constant(text)))


def ssrc64(text):
    if register(text):
        return sub("SSrc64.reg", scalar(text))
    return sub("SSrc64.lit", bits(constant(text, 64), 64))


def vsrc(text):
    found = register(text)
    if found and found[0] != "s":
        return sub("VSrc.vgpr", vector(text))
    return sub("VSrc.scalar", ssrc(text))


def vsrc64(text):
    found = register(text)
    if found and found[0] == "v":
        return sub("VSrc64.vgpr", vector(text))
    return sub("VSrc64.scalar", ssrc64(text))


def fsrc64(text):
    text = text.strip()
    if negated := re.fullmatch(r"neg\((.*)\)", text):
        return fsrc64(negated[1]).replace(boolean(False), boolean(True))
    if re.fullmatch(r"-?\d\.\d", text):
        code = struct.unpack("<Q", struct.pack("<d", float(text)))[0]
        source = sub("VSrc64.scalar", sub("SSrc64.lit", bits(code, 64)))
        return record(source=source, negative="false")
    negative = bool(re.match(r"-[vs]", text))
    return record(source=vsrc64(text[negative:]), negative=boolean(negative))


def sign_source(text):
    """An operand with the modifiers of a sign bit."""
    text = text.strip()
    if wrapped := re.fullmatch(r"neg\((.*)\)", text):
        return record(source=vsrc(wrapped[1]), absolute="false", negative="true")
    negative = text.startswith("-") and not re.fullmatch(r"-[\d.]+", text)
    text = text[negative:]
    absolute = text.startswith("|")
    return record(
        source=vsrc(text.strip("|")),
        absolute=boolean(absolute),
        negative=boolean(negative),
    )


def sdwa_part(text):
    kind, _, index = text.partition("_")
    if kind == "DWORD":
        return "AMDGPU.Select.word"
    if kind == "WORD":
        return f"AMDGPU.Select.half {boolean(index == '1')}"
    return f"AMDGPU.Select.byte {index}"


def sdwa_source(text, part):
    extended = re.fullmatch(r"sext\((.*)\)", text)
    return record(
        source=vsrc(extended[1] if extended else text),
        select=sdwa_part(part),
        signed=boolean(extended),
    )


def fsrc(text, flip=False):
    text = text.strip()
    if wrapped := re.fullmatch(r"neg\((.*)\)", text):
        return record(source=vsrc(wrapped[1]), negative=boolean(not flip))
    negative = bool(re.match(r"-[vs]", text))
    return record(source=vsrc(text[negative:]), negative=boolean(negative != flip))


def half_source(text, upper=False, flip=False):
    """An operand of a binary16 operation."""
    text = text.strip()
    if wrapped := re.fullmatch(r"neg\((.*)\)", text):
        text, flip = wrapped[1], not flip
    elif re.match(r"-[vs]", text):
        text, flip = text[1:], not flip
    if re.fullmatch(r"-?\d\.\d", text):
        code = int.from_bytes(struct.pack("<e", float(text)), "little")
        source = sub("VSrc.scalar", sub("SSrc.lit", bits(code)))
    else:
        source = vsrc(text)
    return record(source=source, upper=boolean(upper), negative=boolean(flip))


def half_operation(name, target, operands, found):
    """Scalar binary16 operations."""
    operation, negated = HALF[name]
    select = found.pop("op_sel", [0] * len(operands))
    sources = [
        half_source(text, select[k], k in negated)
        for k, text in enumerate(operands[1:])
    ]
    sources += [half_source("0")] * (3 - len(sources))
    return app("Instr.f16", target, f"(AMDGPU.F16Op.{operation})", boolean(select[-1]), vector(operands[0]), *sources)  # fmt: skip


def packed_halves(name, target, operands, found):
    count = len(operands) - 1
    low, high = (found.pop(key, [k] * count) for k, key in enumerate(("op_sel", "op_sel_hi")))  # fmt: skip
    negated = [found.pop(key, [0] * count) for key in ("neg_lo", "neg_hi")]
    pairs = [
        f"({half_source(text, low[k], negated[0][k])}, {half_source(text, high[k], negated[1][k])})"
        for k, text in enumerate(operands[1:])
    ]
    pairs += [f"({half_source('0')}, {half_source('0')})"] * (3 - count)
    return app("Instr.pkF16", target, f"(AMDGPU.F16Op.{HALVES[name]})", vector(operands[0]), *pairs)  # fmt: skip


def modifiers(text):
    """Split `name:value` modifiers and flags from the operands."""
    found = {}
    pattern = r"\s(offset[01]?|bitop3|op_sel_hi|op_sel|neg_lo|neg_hi|quad_perm|row_ror|row_shr|row_bcast|row_mask|bank_mask|bound_ctrl|dst_sel|dst_unused|src0_sel|src1_sel|cbsz|blgp):(\[[^\]]*\]|\S+)"

    def take(match):
        value = match[2]
        found[match[1]] = (
            [int(x) for x in value[1:-1].split(",")] if value[0] == "[" else value
        )
        return ""

    # Recent LLVM versions print `lit(value)` for a literal that has an inline form.
    text = re.sub(r"\blit\((\S+?)\)", r"\1", text)
    text = re.sub(pattern, take, " " + text)
    text = re.sub(
        r"\s(offen|idxen|lds|row_half_mirror|row_mirror|sc0|clamp)\b",
        lambda m: found.update({m[1]: True}) or "",
        text,
    )
    return [part.strip() for part in text.split(",") if part.strip()], found


def dpp(found):
    if found.pop("bank_mask", "0xf") != "0xf":
        raise ValueError("DPP mask")
    if "quad_perm" in found:
        return sub("Dpp.quadPerm", *found.pop("quad_perm"))
    if "row_ror" in found:
        return sub("Dpp.rowRor", found.pop("row_ror"))
    if "row_shr" in found:
        return sub("Dpp.rowShr", found.pop("row_shr"))
    if "row_bcast" in found:
        return f"(AMDGPU.Dpp.rowBcast{found.pop('row_bcast')})"
    if found.pop("row_mirror", False):
        return "(AMDGPU.Dpp.rowMirror)"
    found.pop("row_half_mirror")
    return "(AMDGPU.Dpp.rowHalfMirror)"


def waitcnt(text):
    counts = {name: int(value) for name, value in re.findall(r"(\w+)\((\d+)\)", text)}
    lgkm = counts.pop("lgkmcnt", 15)
    vm = counts.pop("vmcnt", 63)
    # Nothing that the decoder accepts raises this counter.
    counts.pop("expcnt", None)
    if counts:
        raise ValueError(f"unexpected counters {counts}")
    if lgkm not in (0, 15):
        if vm != 63:
            return app("Instr.waitBoth", vm, lgkm)
        return app("Instr.waitLgkm", lgkm)
    return app(
        "Instr.waitcnt", "none" if vm == 63 else f"(some {vm})", boolean(lgkm == 0)
    )


SCALAR_ALU = {
    "s_add_i32": "addI32", "s_sub_i32": "subI32", "s_mul_i32": "mulI32", "s_and_b32": "andB32",
    "s_lshl_b32": "lshlB32", "s_lshr_b32": "lshrB32", "s_ashr_i32": "ashrI32",
    "s_add_u32": "addU32", "s_sub_u32": "subU32", "s_min_i32": "minI32", "s_min_u32": "minU32",
    "s_max_i32": "maxI32", "s_max_u32": "maxU32", "s_or_b32": "orB32", "s_xor_b32": "xorB32",
    "s_andn2_b32": "andn2B32", "s_bfe_u32": "bfeU32", "s_bfe_i32": "bfeI32",
    "s_mul_hi_u32": "mulHiU32", "s_mul_hi_i32": "mulHiI32", "s_lshl1_add_u32": "lshlAddU32 1",
    "s_lshl2_add_u32": "lshlAddU32 2", "s_lshl3_add_u32": "lshlAddU32 3",
    "s_lshl4_add_u32": "lshlAddU32 4",
}  # fmt: skip
SCALAR_COMPARE = {
    "s_cmp_lg_u32": "lgU32", "s_cmp_gt_i32": "gtI32", "s_cmp_ge_i32": "geI32",
    "s_cmp_lt_i32": "ltI32", "s_bitcmp0_b32": "bitcmp0", "s_bitcmp1_b32": "bitcmp1",
    "s_cmp_le_i32": "leI32", "s_cmp_gt_u32": "gtU32", "s_cmp_ge_u32": "geU32",
    "s_cmp_lt_u32": "ltU32", "s_cmp_le_u32": "leU32", "s_cmp_lg_i32": "lgU32",
}  # fmt: skip
SCALAR_SHIFT = {"s_lshl_b64": "lshl", "s_lshr_b64": "lshr", "s_ashr_i64": "ashr"}
SCALAR_64 = {
    "s_or_b64": "or", "s_andn2_b64": "andn2", "s_xor_b64": "xor", "s_nor_b64": "nor",
    "s_orn2_b64": "orn2",
}  # fmt: skip
VECTOR_2 = {
    "v_and_b32": "and", "v_or_b32": "or", "v_xor_b32": "xor", "v_lshlrev_b32": "lshlrev",
    "v_lshrrev_b32": "lshrrev", "v_add_u32": "addU32", "v_mul_lo_u32": "mulLoU32",
    "v_mul_u32_u24": "mulU24", "v_cvt_pk_bf16_f32": "cvtPkBf16", "v_min_i32": "minI32",
    "v_max_i32": "maxI32", "v_min_u32": "minU32", "v_max_u32": "maxU32", "v_ashrrev_i32": "ashrrev",
    "v_sub_u32": "subU32", "v_add_i32": "addU32", "v_sub_i32": "subU32", "v_mul_hi_u32": "mulHiU32", "v_mul_hi_i32": "mulHiI32",
    "v_bcnt_u32_b32": "bcnt", "v_bfm_b32": "bfm", "v_pk_add_u16": "pkAddU16",
    "v_pk_sub_u16": "pkSubU16", "v_mul_i32_i24": "mulI24", "v_lshlrev_b16": "lshlrevB16",
    "v_lshrrev_b16": "lshrrevB16", "v_add_u16": "addU16", "v_sub_u16": "subU16", "v_mul_lo_u16": "mulLoU16",
    "v_pack_b32_f16": "packB32F16", "v_cvt_pk_f16_f32": "cvtPkF16F32",
}  # fmt: skip
VECTOR_3 = {
    "v_add_lshl_u32": "addLshl", "v_add3_u32": "add3", "v_xad_u32": "xad",
    "v_lshl_add_u32": "lshlAdd", "v_lshl_or_b32": "lshlOr", "v_and_or_b32": "andOr",
    "v_or3_b32": "or3", "v_bfe_i32": "bfeI32", "v_perm_b32": "perm", "v_bfe_u32": "bfeU32",
    "v_bfi_b32": "bfi", "v_alignbit_b32": "alignbit", "v_min3_i32": "min3I32",
    "v_med3_i32": "med3I32", "v_mad_u32_u24": "madU24", "v_sad_u16": "sadU16",
}  # fmt: skip
FLOAT_2 = {
    "v_add_f32": "add", "v_mul_f32": "mul", "v_max_f32": "max", "v_min_f32": "min",
    "v_ldexp_f32": "ldexp", "v_subrev_f32": "subrev",
}  # fmt: skip
VECTOR_COMPARE = {
    "v_cmp_u_f32": "unordF32", "v_cmp_eq_f32": "eqF32", "v_cmp_gt_f32": "gtF32",
    "v_cmp_neq_f32": "neqF32", "v_cmp_o_f32": "ordF32",
    **{f"v_cmp_{name}_f32": f"{name}F32"
       for name in ("lt", "le", "ge", "lg", "nge", "nlg", "ngt", "nle", "nlt")},
}  # fmt: skip
VECTOR_1 = {
    "v_mov_b32": "mov", "v_accvgpr_read_b32": "mov", "v_accvgpr_write_b32": "mov",
    "v_accvgpr_mov_b32": "mov",
    "v_bfrev_b32": "bfrev", "v_not_b32": "not", "v_ffbh_u32": "ffbhU32", "v_ffbh_i32": "ffbhI32",
}  # fmt: skip
SHIFT_64 = {"v_lshlrev_b64": "lshl", "v_lshrrev_b64": "lshr", "v_ashrrev_i64": "ashr"}
APPROXIMATE = {"v_exp_f32": "exp", "v_log_f32": "log", "v_rcp_f32": "rcp", "v_sqrt_f32": "sqrt",
               "v_rsq_f32": "rsq", "v_rcp_iflag_f32": "rcpIflag"}  # fmt: skip
FLOAT_1 = {
    "v_floor_f32": "floor", "v_ceil_f32": "ceil", "v_trunc_f32": "trunc", "v_rndne_f32": "rndne",
    "v_cvt_f32_i32": "cvtF32I32", "v_cvt_f32_u32": "cvtF32U32", "v_cvt_i32_f32": "cvtI32F32",
    "v_cvt_u32_f32": "cvtU32F32", "v_cvt_f16_f32": "cvtF16F32", "v_cvt_f32_f16": "cvtF32F16",
    "v_cvt_f32_bf16": "cvtF32Bf16",
}  # fmt: skip
SHAPES = {"32x32x16": 16, "32x32x8": 16, "16x16x16": 4}
LDS_READS = {"ds_read_b64": 2, "ds_read_b128": 4}
LDS_WRITES = {"ds_write_b32": 1, "ds_write_b128": 4}
# Dwords of each part and the byte stride of its offset.
LDS_READ_PAIRS = {
    "ds_read2_b32": (1, 4), "ds_read2st64_b32": (1, 256), "ds_read2_b64": (2, 8),
    "ds_read2st64_b64": (2, 512),
}  # fmt: skip
LDS_WRITE_PAIRS = {
    "ds_write2_b32": (1, 4), "ds_write2st64_b32": (1, 256), "ds_write2_b64": (2, 8),
    "ds_write2st64_b64": (2, 512),
}  # fmt: skip


NARROW_LOAD = re.compile(
    r"(?:ds_read|buffer_load|global_load|flat_load)_"
    r"(?:([ui])(8|16)|([us]?)(byte|short))(_d16)?(_hi)?"
)
NARROW_STORE = re.compile(
    r"(?:ds_write|buffer_store|global_store|flat_store)_(b8|b16|byte|short)(_d16_hi)?"
)
DOUBLE = {"v_add_f64": "add", "v_mul_f64": "mul", "v_fma_f64": "fma", "v_fmac_f64": "fma", "v_rcp_f64": "rcp",
          "v_div_fixup_f64": "divFixup", "v_min_f64": "min", "v_max_f64": "max", "v_sqrt_f64": "sqrt",
          "v_rsq_f64": "rsq", "v_trunc_f64": "trunc", "v_ceil_f64": "ceil", "v_rndne_f64": "rndne",
          "v_floor_f64": "floor"}  # fmt: skip
# The outcomes a comparison accepts: 1 less, 2 equal, 4 greater, 8 unordered.
DOUBLE_COMPARE = {
    "f": 0, "lt": 1, "eq": 2, "le": 3, "gt": 4, "lg": 5, "ge": 6, "o": 7, "u": 8, "nge": 9, "nlg": 10,
    "ngt": 11, "nle": 12, "neq": 13, "nlt": 14, "tru": 15,
}  # fmt: skip
# The operation and the operands it negates.
HALF = {"v_add_f16": ("add", ()), "v_sub_f16": ("add", (1,)), "v_subrev_f16": ("add", (0,)),
        "v_mul_f16": ("mul", ()), "v_max_f16": ("max", ()), "v_min_f16": ("min", ()),
        "v_fma_f16": ("fma", ())}  # fmt: skip
HALVES = {f"v_pk_{name}_f16": name for name in ("fma", "add", "mul", "min", "max")}
MEMORY_ATOMICS = {
    "swap": "swap", "cmpswap": "cmpswap", "add": "add", "sub": "sub", "smin": "smin",
    "umin": "umin", "smax": "smax", "umax": "umax", "and": "and", "or": "or", "xor": "xor",
    "inc": "inc", "dec": "dec", "add_f32": "addF32Global", "pk_add_bf16": "pkAddBf16",
}  # fmt: skip
LDS_ATOMICS = {
    "add_u32": "add", "sub_u32": "sub", "rsub_u32": "rsub", "inc_u32": "inc", "dec_u32": "dec",
    "min_i32": "smin", "max_i32": "smax", "min_u32": "umin", "max_u32": "umax", "and_b32": "and",
    "or_b32": "or", "xor_b32": "xor", "cmpst_b32": "cmpswap", "add_f32": "addF32",
    "wrxchg_b32": "swap",
}  # fmt: skip


def lds_atomic(name, target, operands, offset):
    returns = "_rtn_" in name
    operation = LDS_ATOMICS[name.removeprefix("ds_").replace("_rtn_", "_")]
    if operation == "addF32":
        operation += f" (AMDGPU.Target.{target})"
    result = f"(some {vector(operands.pop(0))})" if returns else "none"
    address = sub("Address.lds", vector(operands[0]), offset)
    # DS_CMPST takes the comparison value first.
    data, compare = vector(operands[-1]), vector(operands[1])
    return app(
        "Instr.atomic", f"(AMDGPU.AtomicOp.{operation})", result, address, data, compare
    )


def is_lds_atomic(name):
    return name.removeprefix("ds_").replace("_rtn_", "_") in LDS_ATOMICS


def narrow(name, target, register_text, address):
    """An 8- or 16-bit access, or None."""
    data = vector(register_text)
    if match := NARROW_LOAD.fullmatch(name):
        short = boolean((match[2] or match[4]) in ("16", "short"))
        signed = boolean((match[1] or match[3]) in ("i", "s"))
        place = (
            f"AMDGPU.Place.half (AMDGPU.Target.{target}) {boolean(match[6])}"
            if match[5]
            else "AMDGPU.Place.word"
        )
        return app(
            "Instr.narrowLoad",
            record(short=short, signed=signed, place=place),
            data,
            address,
        )
    match = NARROW_STORE.fullmatch(name)
    short = boolean(match[1] in ("b16", "short"))
    return app("Instr.narrowStore", short, boolean(match[2]), data, address)


def flat_memory(name, target, operands, found):
    """Global and flat memory. Their last operand names the scalar base and holds the modifiers."""
    segment, _, operation = name.partition("_")
    offset = int(found.pop("offset", 0))
    returns = bool(found.pop("sc0", False))
    loads = "load" in name
    if loads or returns:
        first, address, *rest = operands
    else:
        address, first, *rest = operands
    if segment == "flat":
        location = sub(
            "Address.flat", f"(AMDGPU.Target.{target})", vector(address), offset
        )
    elif rest[-1] == "off":
        location = sub("Address.global", vector(address), offset)
    else:
        location = sub("Address.globalBase", scalar(rest[-1]), vector(address), offset)
    if operation.startswith("atomic_"):
        data = vector(rest[0] if returns else first)
        result = f"(some {vector(first)})" if returns else "none"
        return atomic(operation[7:], target, result, location, data)
    if match := re.fullmatch(r"(load|store)_dword(?:x(\d))?", operation):
        return app(f"Instr.{match[1]}", int(match[2] or 1), vector(first), location)
    return narrow(name, target, first, location)


def atomic(operation, target, result, location, data):
    if operation.endswith("_x2") or operation == "add_f64":
        operation = operation.removesuffix("_x2")
        constructor = operation
        if operation == "add_f64":
            constructor = f"addF64 (AMDGPU.Target.{target})"
        return app(
            "Instr.wideAtomic",
            f"(AMDGPU.WideAtomicOp.{constructor})",
            result,
            location,
            data,
            data + 2 * (operation == "cmpswap"),
        )
    constructor = MEMORY_ATOMICS[operation]
    if constructor in ("addF32Global", "pkAddBf16"):
        constructor += f" (AMDGPU.Target.{target})"
    compare = data + (operation == "cmpswap")
    return app(
        "Instr.atomic",
        f"(AMDGPU.AtomicOp.{constructor})",
        result,
        location,
        data,
        compare,
    )


def words_of(first, count, offset):
    return [f"({first + k}, {offset + 4 * k})" for k in range(count)]


def listing(items):
    return "[" + ", ".join(map(str, items)) + "]"


def pair_half(text, upper):
    if not register(text):
        if upper:
            raise ValueError("upper half of a constant")
        return vsrc(text)
    kind, index = register(text)
    if kind == "s":
        return sub("VSrc.scalar", sub("SSrc.reg", index + upper))
    return sub("VSrc.vgpr", vector(text) + upper)


def matrix_form(shape, elements):
    kinds = elements.split("_")
    if len(kinds) == 2:
        first, second = (f"AMDGPU.Fp8Kind.{kind}" for kind in kinds)
        element = f"(AMDGPU.MatrixFormat.fp8 {first} {second})"
    else:
        element = f"AMDGPU.MatrixFormat.{elements}"
    deep_shapes = (
        ("16x16x64", "32x32x32") if elements == "i8" else ("16x16x32", "32x32x16")
    )
    deep = len(kinds) == 1 and shape in deep_shapes
    large = boolean(shape.startswith("32"))
    return record(format=element, large=large, deep=boolean(deep), clamp="false")


def small_matrix(name, this_target, operands, found):
    """A product whose controls CBSZ and BLGP name the formats of its factors, with or without scales."""
    kinds = {"0": "AMDGPU.Fp8Kind.fp8", "1": "AMDGPU.Fp8Kind.bf8"}
    first, second = (kinds[found.pop(key, "0")] for key in ("cbsz", "blgp"))
    form = record(
        format=f"(AMDGPU.MatrixFormat.fp8 {first} {second})",
        large=boolean("32x32x64" in name), deep="true", clamp="false",
    )  # fmt: skip
    if operands[0][0] != operands[3][0] and register(operands[3]):
        raise ValueError("addend and result in different register files")
    addend = operands[3]
    addend = f"(Sum.inl {vector(addend)})" if register(addend) else f"(Sum.inr {bits(constant(addend))})"  # fmt: skip
    factors = [*map(vector, operands[:3]), addend]
    if "_scale_" not in name:
        return app("Instr.matrix", this_target, form, *factors)
    low, high = found.pop("op_sel", [0, 0, 0]), found.pop("op_sel_hi", [1, 1, 1])
    scales = [f"({vector(operands[4 + k])}, {low[k] + 2 * high[k]})" for k in (0, 1)]
    return app("Instr.matrixScaled", this_target, form, *factors, *scales)


def packed(operation, target, operands, found):
    this_target = f"(AMDGPU.Target.{target})"
    count = len(operands) - 1
    select = {
        "op_sel": [0] * count, "op_sel_hi": [1] * count,
        "neg_lo": [0] * count, "neg_hi": [0] * count,
    }  # fmt: skip
    select.update({key: found.pop(key) for key in list(found) if key in select})
    default = all(set(select[key]) == {key == "op_sel_hi"} for key in select)
    dst = vector(operands[0])
    kinds = {(register(text) or "c")[0] for text in operands[1:]}
    if operation == "mov":
        if select["op_sel_hi"] != [1, 1] or any(select["neg_lo"] + select["neg_hi"]):
            raise ValueError("modifier of v_pk_mov_b32")
        halves = [
            pair_half(text, upper)
            for text, upper in zip(operands[1:], select["op_sel"], strict=True)
        ]
        return app("Instr.pkMov", dst, *halves)
    if default and kinds == {"v"}:
        sources = [vector(text) for text in operands[1:]]
        if operation == "fma":
            return app("Instr.pkFma", this_target, dst, *sources)
        return app(
            "Instr.pk2", this_target, f"(AMDGPU.PkOp2.{operation})", dst, *sources
        )

    def half(text, upper, negative):
        return record(source=pair_half(text, upper), negative=boolean(negative))

    sources = [
        record(
            low=half(text, select["op_sel"][k], select["neg_lo"][k]),
            high=half(text, select["op_sel_hi"][k], select["neg_hi"][k]),
        )
        for k, text in enumerate(operands[1:])
    ]
    if operation == "fma":
        return app("Instr.pkSelFma", this_target, dst, *sources)
    return app(
        "Instr.pkSel2", this_target, f"(AMDGPU.PkOp2.{operation})", dst, *sources
    )


def lds(name, target, operands, found):
    offset = int(found.pop("offset", 0))
    pair = [int(found.pop("offset0", 0)), int(found.pop("offset1", 0))]
    first = vector(operands[0])
    if name == "ds_read_b32":
        return app("Instr.dsRead32", first, vector(operands[1]), offset)
    if name in LDS_READS:
        count = LDS_READS[name]
        offsets = [offset + 4 * k for k in range(count)]
        return app(
            "Instr.dsRead", 4 * count, first, vector(operands[1]), listing(offsets)
        )
    if name in LDS_READ_PAIRS:
        count, stride = LDS_READ_PAIRS[name]
        offsets = [part * stride + 4 * k for part in pair for k in range(count)]
        return app(
            "Instr.dsRead", 4 * count, first, vector(operands[1]), listing(offsets)
        )
    if name == "ds_read_b64_tr_b8":
        return app("Instr.dsReadTr8", f"(AMDGPU.Target.{target})", vector(operands[0]), vector(operands[1]), offset)  # fmt: skip
    if name == "ds_read_b64_tr_b16":
        return app(
            "Instr.dsReadTr16",
            f"(AMDGPU.Target.{target})",
            first,
            vector(operands[1]),
            offset,
        )
    if permute := re.fullmatch(r"ds_(bp|p)ermute_b32", name):
        kind = {"bp": "Bp", "p": "P"}[permute[1]]
        return app(f"Instr.ds{kind}ermute", *map(vector, operands), offset)
    if is_lds_atomic(name):
        return lds_atomic(name, target, operands, offset)
    if NARROW_LOAD.fullmatch(name):
        return narrow(
            name, target, operands[0], sub("Address.lds", vector(operands[1]), offset)
        )
    if NARROW_STORE.fullmatch(name):
        return narrow(name, target, operands[1], sub("Address.lds", first, offset))
    if name == "ds_write_b64":
        return app("Instr.dsWrite64", first, vector(operands[1]), offset)
    if name in LDS_WRITES:
        count = LDS_WRITES[name]
        words = words_of(vector(operands[1]), count, offset)
        return app("Instr.dsWrite", 4 * count, first, listing(words))
    count, stride = LDS_WRITE_PAIRS[name]
    words = [
        word
        for text, part in zip(operands[1:], pair, strict=True)
        for word in words_of(vector(text), count, part * stride)
    ]
    return app("Instr.dsWrite", 4 * count, first, listing(words))


def memory(name, target, operands, found):
    offset = int(found.pop("offset", 0))
    if name.startswith("buffer_") and "dword" not in name:
        return buffer_other(name, target, operands, offset, found)
    match = re.fullmatch(r"(buffer|scratch)_(load|store)_dword(?:x(\d))?", name)
    count = int(match[3] or 1)
    if match[1] == "scratch":
        if offset % 4:
            raise ValueError("unaligned scratch offset")
        if match[2] == "load":
            data, *address = operands
        else:
            first, data, last = operands
            address = [first, last]
        if address != ["off", "off"]:
            raise ValueError("scratch address register")
        kind = "scratchLoad" if match[2] == "load" else "scratchStore"
        return app(f"Instr.{kind}", count, vector(data), offset // 4)
    if found.pop("idxen", False):
        if offset or operands[3] != "0" or found.pop("lds", False):
            raise ValueError("offset of an indexed buffer access")
        location = sub(
            "Address.bufferIndex", vector(operands[1]), scalar(operands[2]), 4 * count
        )
        return app(f"Instr.{match[2]}", count, vector(operands[0]), location)
    if not found.pop("offen", False):
        raise ValueError("buffer address")
    if found.pop("lds", False):
        return app(
            "Instr.ldsLoad",
            f"(AMDGPU.Target.{target})",
            count,
            vector(operands[0]),
            scalar(operands[1]),
            ssrc(operands[2]),
        )
    base = operands[3].split()[0]
    if extra := operands[3].split()[1:]:
        offset = int(extra[0].removeprefix("offset:"))
    data, address, resource = (
        vector(operands[0]),
        vector(operands[1]),
        scalar(operands[2]),
    )
    if base != "0":
        location = sub(
            "Address.bufferBase",
            f"(AMDGPU.Target.{target})",
            address,
            resource,
            ssrc(base),
            offset,
        )
        return app(f"Instr.{match[2]}", count, data, location)
    if match[2] == "load":
        return app("Instr.bufferLoad", count, data, address, resource, offset)
    if count == 1:
        return app("Instr.bufferStore", data, address, resource, offset)
    return app("Instr.bufferStores", count, data, address, resource, offset)


def buffer_other(name, target, operands, offset, found):
    returns = bool(found.pop("sc0", False))
    if not found.pop("offen", False):
        raise ValueError("buffer address")
    address, resource = vector(operands[1]), scalar(operands[2])
    if operands[3] == "0":
        location = sub("Address.buffer", address, resource, offset)
    else:
        location = sub("Address.bufferBase", f"(AMDGPU.Target.{target})", address, resource, ssrc(operands[3]), offset)  # fmt: skip
    if not name.startswith("buffer_atomic_"):
        return narrow(name, target, operands[0], location)
    data = vector(operands[0])
    result = f"(some {data})" if returns else "none"
    return atomic(name.removeprefix("buffer_atomic_"), target, result, location, data)


def expected(text, target):
    """The instruction that a line of disassembly stands for, as Lean prints it."""
    name, _, rest = text.partition(" ")
    if name in ("buffer_inv", "buffer_wbl2"):
        # Without SC1 they do nothing on a device whose workgroups stay on one compute unit.
        if "sc1" not in rest.split():
            return app("Instr.nop", 1)
        kind = "writeBack" if name == "buffer_wbl2" else "invalidate"
        return app("Instr.cacheControl", f"(AMDGPU.CacheOp.{kind})")
    if re.match(r"(buffer|flat|global)_(load|store)", name):
        # The cache controls of loads and stores have no meaning in the model.
        rest = re.sub(r" (sc0|sc1|nt)\b", "", rest)
    if re.match(r"(buffer|flat|global)_atomic_", name):
        # The scope of an atomic operation has none either.
        rest = re.sub(r" sc1\b", "", rest)
    rest = rest.strip()
    encoding = re.search(r"_(e32|e64|dpp|sdwa)$", name)
    base = name[: encoding.start()] if encoding else name
    encoding = encoding[1] if encoding else ""
    this_target = f"(AMDGPU.Target.{target})"
    if name in ("s_sleep", "s_setprio", "s_icache_inv") or base == "v_nop":
        return app("Instr.nop", 1)
    if name == "s_setreg_imm32_b32":
        offset, width, value = map(
            int,
            re.fullmatch(r"hwreg\(HW_REG_MODE, (\d+), (\d+)\), (\d+)", rest).groups(),
        )
        return app("Instr.setMode", offset, width, value, "false")
    if name == "s_set_gpr_idx_off":
        return app("Instr.setMode", 27, 1, 0, "false")
    if name == "s_set_gpr_idx_on":
        index, operand = rest.split(", ")
        if operand != "gpr_idx(SRC0)":
            raise ValueError(f"VGPR indexing of {operand}")
        return app("Instr.indexOn", ssrc(index))
    if name == "s_nop":
        return app("Instr.nop", int(rest, 0) + 1)
    if name == "s_trap":
        return app("Instr.trap", int(rest, 0))
    if name in ("s_endpgm", "s_barrier"):
        return app(f"Instr.{name[2:]}")
    if name == "s_waitcnt":
        return waitcnt(rest)
    if name == "s_branch" or name.startswith("s_cbranch_"):
        offset = int(rest.split()[0], 0)
        offset -= 0x10000 if offset >= 0x8000 else 0
        if name == "s_branch":
            return app("Instr.branch", offset)
        return app("Instr.cbranch", f"(AMDGPU.Cond.{name[10:]})", offset)

    operands, found = modifiers(rest)
    result = translate(name, base, encoding, this_target, target, operands, found)
    if found:
        raise ValueError(f"unused modifiers {found}")
    return result


def signed16(text):
    return str((int(text, 0) ^ 0x8000) - 0x8000)


def translate(name, base, encoding, this_target, target, operands, found):
    if compare := re.fullmatch(r"s_cmpk_(\w+)_([iu]32)", name):
        # The constant is extended by the type of the comparison.
        name = f"s_cmp_{compare[1]}_{compare[2]}"
        if compare[2] == "i32":
            operands = [operands[0], signed16(operands[1])]
    if name == "s_mulk_i32":
        name, operands = "s_mul_i32", [operands[0], operands[0], signed16(operands[1])]
    if name in ("s_not_b32", "s_abs_i32"):
        operation = f"(AMDGPU.SOp1.{name[2:-4]})"
        return app("Instr.sop1", operation, scalar(operands[0]), ssrc(operands[1]))
    if name in ("s_addc_u32", "s_subb_u32"):
        subtract = boolean(name == "s_subb_u32")
        return app(
            "Instr.saddCarry", subtract, scalar(operands[0]), *map(ssrc, operands[1:])
        )
    if name in SCALAR_SHIFT:
        operation = f"(AMDGPU.VShift64.{SCALAR_SHIFT[name]})"
        dst, value, amount = operands
        return app(
            "Instr.sshift64", operation, scalar(dst), ssrc64(value), ssrc(amount)
        )
    if name in ("s_cmp_eq_u64", "s_cmp_lg_u64"):
        return app("Instr.scmp64", boolean("_eq_" in name), *map(ssrc64, operands))
    if save := re.fullmatch(r"s_(and|or|andn2)_saveexec_b64", name):
        operation = f"(AMDGPU.SaveOp.{save[1]})"
        return app(
            "Instr.saveexec", operation, scalar(operands[0]), ssrc64(operands[1])
        )
    if name.startswith("ds_"):
        return lds(name, target, operands, found)
    if name.startswith(("global_", "flat_")):
        return flat_memory(name, target, operands, found)
    if name.startswith(("buffer_", "scratch_")):
        return memory(name, target, operands, found)
    if name.startswith("v_pk_") and base not in VECTOR_2 and base not in HALVES:
        return packed(name.split("_")[2], target, operands, found)
    if name in ("s_mov_b32", "s_movk_i32"):
        value = operands[1]
        if name == "s_movk_i32":
            value = signed16(value)
        return app("Instr.smov", scalar(operands[0]), ssrc(value))
    if name == "s_addk_i32":
        value = signed16(operands[1])
        dst = scalar(operands[0])
        return app(
            "Instr.sop2", "(AMDGPU.SOp2.addI32)", dst, ssrc(operands[0]), ssrc(value)
        )
    if name == "s_mov_b64" and operands[1] == "src_shared_base":
        return app("Instr.smovSharedBase", this_target, scalar(operands[0]))
    if name == "s_mov_b64":
        return app("Instr.smov64", scalar(operands[0]), ssrc64(operands[1]))
    if name == "s_bitset1_b32":
        dst, bit = operands
        return app(
            "Instr.sop2", "(AMDGPU.SOp2.bitset1B32)", scalar(dst), ssrc(dst), ssrc(bit)
        )
    if name in SCALAR_ALU:
        operation = f"(AMDGPU.SOp2.{SCALAR_ALU[name]})"
        if name.startswith("s_max_"):
            operation = f"{operation[:-1]} {this_target})"
        return app(
            "Instr.sop2", operation, scalar(operands[0]), *map(ssrc, operands[1:])
        )
    if name == "s_cselect_b32":
        return app("Instr.scselect32", scalar(operands[0]), *map(ssrc, operands[1:]))
    if name in ("s_and_b64", "s_cselect_b64"):
        constructor = {"s_and_b64": "sand64", "s_cselect_b64": "scselect64"}[name]
        return app(
            f"Instr.{constructor}", scalar(operands[0]), *map(ssrc64, operands[1:])
        )
    if name == "s_not_b64":
        return app("Instr.snot64", scalar(operands[0]), ssrc64(operands[1]))
    if name == "s_ff1_i32_b64":
        return app("Instr.sff1", scalar(operands[0]), ssrc64(operands[1]))
    if name in SCALAR_64:
        operation = f"(AMDGPU.SOp64.{SCALAR_64[name]})"
        return app(
            "Instr.sop64", operation, scalar(operands[0]), *map(ssrc64, operands[1:])
        )
    if name in ("s_cmp_eq_u32", "s_cmp_eq_i32"):
        return app("Instr.scmpEqU32", *map(ssrc, operands))
    if name in SCALAR_COMPARE:
        return app(
            "Instr.scmp", f"(AMDGPU.SCmp.{SCALAR_COMPARE[name]})", *map(ssrc, operands)
        )
    if name.startswith("s_load_dword"):
        count = int(name.partition("dwordx")[2] or 1)
        base_register = scalar(operands[1])
        if register(operands[2]):
            return app(
                "Instr.sloadOffset",
                count,
                scalar(operands[0]),
                base_register,
                scalar(operands[2]),
                int(str(found.pop("offset", 0)), 0),
            )
        return app(
            "Instr.sload",
            count,
            scalar(operands[0]),
            base_register,
            int(operands[2], 0),
        )
    if base == "v_readfirstlane_b32":
        return app("Instr.readfirstlane", scalar(operands[0]), vector(operands[1]))
    if name == "v_readlane_b32":
        return app(
            "Instr.readlane",
            scalar(operands[0]),
            vector(operands[1]),
            ssrc(operands[2]),
        )
    if name == "v_writelane_b32":
        return app("Instr.writelane", vector(operands[0]), *map(ssrc, operands[1:]))
    if swap := re.fullmatch(r"v_permlane(16|32)_swap_b32", base):
        # The first operand of the pseudocode is SRC0, which the text puts last.
        return app(
            f"Instr.permlane{swap[1]}Swap", vector(operands[1]), vector(operands[0])
        )
    if base.startswith("v_cmp_"):
        dst = scalar(operands[0])
        if wide := re.fullmatch(r"v_cmp_(lt|eq|le|gt|ne|ge)_([iu])64", base):
            return app(
                "Instr.vcmp64",
                boolean(wide[2] == "i"),
                f"(AMDGPU.Lowering.Ops.Compare.{wide[1]})",
                dst,
                *map(vsrc64, operands[1:]),
            )
        if base in VECTOR_COMPARE and any(
            re.match(r"\||-[vs|]", text) for text in operands[1:]
        ):
            operation = f"(AMDGPU.VCmp.{VECTOR_COMPARE[base]})"
            return app(
                "Instr.vcmpSign", operation, dst, *map(sign_source, operands[1:])
            )
        if base == "v_cmp_lt_f64":
            return app("Instr.vcmpLtF64", dst, *map(fsrc64, operands[1:]))
        if encoding == "sdwa":
            comparison = re.fullmatch(r"v_cmp_(lt|eq|le|gt|ne|ge)_u16", base)[1]
            operation = f"(AMDGPU.VCmp.u16 (AMDGPU.Lowering.Ops.Compare.{comparison}))"
            sources = [
                sdwa_source(text, found.pop(key))
                for text, key in zip(
                    operands[1:], ("src0_sel", "src1_sel"), strict=True
                )
            ]
            return app("Instr.vcmpSdwa", operation, dst, *sources)
        if double := re.fullmatch(r"v_cmp_(\w+)_f64", base):
            accept = f"0x{DOUBLE_COMPARE[double[1]]:x}#4"
            return app("Instr.vcmpF64", accept, dst, *map(fsrc64, operands[1:]))
        sources = list(map(vsrc, operands[1:]))
        if base == "v_cmp_gt_i32":
            return app("Instr.vcmpGtI32", dst, *sources)
        integer = re.fullmatch(r"v_cmp_(lt|eq|le|gt|ne|ge)_([iu]32|u16)", base)
        comparison = (
            f"{integer[2]} (AMDGPU.Lowering.Ops.Compare.{integer[1]})"
            if integer
            else VECTOR_COMPARE[base]
        )
        return app("Instr.vcmp", f"(AMDGPU.VCmp.{comparison})", dst, *sources)
    if name.endswith("_f8f6f4"):
        return small_matrix(name, this_target, operands, found)
    if name in ("v_cvt_pk_fp8_f32", "v_cvt_scalef32_pk_fp8_f32"):
        upper = "op_sel" in found and found.pop("op_sel")[-1] == 1
        scale = f"(some {vsrc(operands[3])})" if len(operands) == 4 else "none"
        return app("Instr.packFp8", this_target, "false", boolean(upper), *map(vector, operands[:3]), scale)  # fmt: skip
    if name == "v_cvt_pk_bf8_f32":
        upper = "op_sel" in found and found.pop("op_sel")[-1] == 1
        return app("Instr.packBf8", this_target, "false", boolean(upper), *map(vector, operands[:3]))  # fmt: skip
    if base in ("v_cvt_pk_f32_fp8", "v_cvt_scalef32_pk_f32_fp8"):
        upper = found.pop("src0_sel", "WORD_0") == "WORD_1"
        upper |= "op_sel" in found and found.pop("op_sel")[0] == 1
        scale = f"(some {vsrc(operands[2])})" if len(operands) == 3 else "none"
        return app("Instr.unpackFp8", this_target, boolean(upper), *map(vector, operands[:2]), scale)  # fmt: skip
    if name.startswith("v_mfma_"):
        shape, elements = re.fullmatch(r"v_mfma_[fi]32_([0-9x]+)_(\w+)", name).groups()
        if operands[0][0] != operands[3][0] and register(operands[3]):
            raise ValueError("addend and result in different register files")
        addend = operands[3]
        addend = (
            f"(Sum.inl {vector(addend)})"
            if register(addend)
            else f"(Sum.inr {bits(constant(addend))})"
        )
        factors = map(vector, operands[:3])
        if elements != "bf16" or shape == "16x16x32":
            form = matrix_form(shape, elements)
            return app("Instr.matrix", this_target, form, *factors, addend)
        return app(
            "Instr.mfma", this_target, f"(AMDGPU.MfmaShape.m{shape})", *factors, addend
        )

    dst = vector(operands[0])
    if encoding == "dpp":
        rows = found.pop("row_mask", "0xf")
        bound = found.pop("bound_ctrl", None) == "1"
        select = dpp(found)
        if base == "v_mov_b32" and rows != "0xf" and bound:
            mask = bits(int(rows, 0), 4)
            return app("Instr.movDppRows", mask, dst, vector(operands[1]), select)
        if rows != "0xf":
            raise ValueError("DPP row mask")
        if base == "v_mov_b32" and not bound:
            return app("Instr.movDppKeep", dst, vector(operands[1]), select)
        if base in ("v_add_f32", "v_subrev_f32") and not bound:
            operation = f"(AMDGPU.FOp2.{FLOAT_2[base]})"
            return app("Instr.fop2Dpp", this_target, "false", "true", operation, dst, *map(vector, operands[1:]), select)  # fmt: skip
        if not bound:
            raise ValueError("DPP without bound control")
        if base == "v_mov_b32":
            return app("Instr.movDpp", dst, vector(operands[1]), select)
        if base == "v_add_f32":
            return app(
                "Instr.addDpp", this_target, dst, *map(vector, operands[1:]), select
            )
        raise ValueError(f"DPP on {base}")
    if encoding == "sdwa" and base in ("v_cvt_f32_f16", "v_cvt_f32_u32"):
        if (found.pop("dst_sel"), found.pop("dst_unused")) != ("DWORD", "UNUSED_PAD"):
            raise ValueError("SDWA result of a conversion")
        operation = f"(AMDGPU.FOp1.{FLOAT_1[base]})"
        source = sdwa_source(operands[1], found.pop("src0_sel"))
        return app("Instr.cvtSdwa", this_target, operation, dst, source)
    if encoding == "sdwa":
        selection = [
            found.pop(k) for k in ("dst_sel", "dst_unused", "src0_sel", "src1_sel")
        ]
        place, unused, *parts = selection
        if unused != "UNUSED_PAD":
            raise ValueError(f"SDWA {unused}")
        plain = parts == ["WORD_1", "DWORD"] and place == "DWORD"
        whole = all(re.fullmatch(r"v\d+", text) for text in operands[1:3])
        if base == "v_and_b32" and plain and whole:
            return app(
                "Instr.vop2", "(AMDGPU.VOp2.andWord1)", dst, *map(vsrc, operands[1:])
            )
        sources = [
            sdwa_source(text, part)
            for text, part in zip(operands[1:3], parts, strict=True)
        ]
        if base == "v_cndmask_b32":
            if place != "DWORD":
                raise ValueError("SDWA destination of v_cndmask_b32")
            return app("Instr.cndmaskSdwa", dst, *sources, scalar(operands[3]))
        if base == "v_subrev_u32":
            base = "v_sub_u32"
            sources.reverse()
        operation = f"(AMDGPU.VOp2.{VECTOR_2[base]})"
        return app("Instr.sdwa", operation, dst, *sources, f"({sdwa_part(place)})")
    if base in HALF:
        return half_operation(base, this_target, operands, found)
    if base in HALVES:
        return packed_halves(base, this_target, operands, found)
    if base == "v_ldexp_f64":
        return app("Instr.f64Ldexp", this_target, dst, fsrc64(operands[1]), vsrc(operands[2]))  # fmt: skip
    if integer := re.fullmatch(r"v_cvt_([iu])32_f64", base):
        return app("Instr.cvtIntF64", boolean(integer[1] == "i"), dst, fsrc64(operands[1]))  # fmt: skip
    if integer := re.fullmatch(r"v_cvt_f64_([iu])32", base):
        return app("Instr.cvtF64Int", boolean(integer[1] == "i"), dst, vsrc(operands[1]))  # fmt: skip
    if base in DOUBLE:
        operation, sources = DOUBLE[base], operands[1:]
        if base == "v_fmac_f64":
            sources.append(operands[0])
        sources += ["0"] * (3 - len(sources))
        operation = f"(AMDGPU.F64Op.{operation})"
        return app("Instr.f64", this_target, operation, dst, *map(fsrc64, sources))
    if base == "v_div_scale_f64":
        return app(
            "Instr.f64Scale",
            this_target,
            dst,
            scalar(operands[1]),
            *map(fsrc64, operands[2:]),
        )
    if base == "v_div_fmas_f64":
        return app("Instr.f64Fmas", this_target, dst, *map(fsrc64, operands[1:]))
    if base == "v_cvt_f32_f64":
        return app("Instr.cvtF32F64", this_target, "false", dst, fsrc64(operands[1]))
    if base == "v_cvt_f64_f32":
        return app("Instr.cvtF64F32", this_target, "false", dst, vsrc(operands[1]))
    if base == "v_mov_b64":
        return app("Instr.vmov64", dst, vsrc64(operands[1]))
    if base == "v_lshl_add_u64":
        _, value, shift, addend = operands
        return app("Instr.lshlAdd64", dst, vsrc64(value), int(shift), vsrc64(addend))
    if base == "v_subrev_u32":
        dst_text, first, second = operands
        base, operands = "v_sub_u32", [dst_text, second, first]
    if base == "v_sub_u32" and found.pop("clamp", False):
        return app(
            "Instr.vop2", "(AMDGPU.VOp2.subClampU32)", dst, *map(vsrc, operands[1:])
        )
    if base in FLOAT_1:
        operation = f"(AMDGPU.FOp1.{FLOAT_1[base]})"
        return app("Instr.fop1", this_target, operation, dst, fsrc(operands[1]))
    if base in VECTOR_1:
        return app(
            "Instr.vop1", f"(AMDGPU.VOp1.{VECTOR_1[base]})", dst, vsrc(operands[1])
        )
    if base in ("v_mbcnt_lo_u32_b32", "v_mbcnt_hi_u32_b32"):
        return app(
            "Instr.mbcnt", boolean("_hi_" in base), dst, *map(vsrc, operands[1:])
        )
    if reverse := re.fullmatch(r"v_(subb?)rev_co_u32", base):
        base = f"v_{reverse[1]}_co_u32"
        operands[2:4] = operands[3], operands[2]
    if carry := re.fullmatch(r"v_(add|addc|sub|subb)_co_u32", base):
        carry_in = f"(some {scalar(operands[4])})" if len(operands) == 5 else "none"
        subtract = boolean(carry[1].startswith("sub"))
        sources = map(vsrc, operands[2:4])
        return app(
            "Instr.addCarry", subtract, dst, scalar(operands[1]), *sources, carry_in
        )
    if base in SHIFT_64:
        value = operands[2]
        is_vector = register(value) and register(value)[0] == "v"
        source = (
            sub("VSrc64.vgpr", vector(value))
            if is_vector
            else sub("VSrc64.scalar", ssrc64(value))
        )
        return app(
            "Instr.shift64",
            f"(AMDGPU.VShift64.{SHIFT_64[base]})",
            dst,
            vsrc(operands[1]),
            source,
        )
    if base in APPROXIMATE:
        operation = f"(AMDGPU.ApproxOp.{APPROXIMATE[base]})"
        return app("Instr.approx", this_target, operation, dst, vsrc(operands[1]))
    if base in VECTOR_2:
        constructor = VECTOR_2[base]
        if constructor in ("cvtPkBf16", "packB32F16", "cvtPkF16F32"):
            constructor += f" {this_target}"
        operation = f"(AMDGPU.VOp2.{constructor})"
        return app("Instr.vop2", operation, dst, *map(vsrc, operands[1:]))
    if base in VECTOR_3:
        operation = f"(AMDGPU.VOp3.{VECTOR_3[base]})"
        return app("Instr.vop3", operation, dst, *map(vsrc, operands[1:]))
    if base == "v_bitop3_b16":
        table = bits(int(found.pop("bitop3", "0"), 0), 8)
        operation = f"(AMDGPU.VOp3.bitop3Half {this_target} {table})"
        return app("Instr.vop3", operation, dst, *map(vsrc, operands[1:]))
    if base == "v_bitop3_b32":
        table = bits(int(found.pop("bitop3", "0"), 0), 8)
        return app(
            "Instr.vop3", f"(AMDGPU.VOp3.bitop3 {table})", dst, *map(vsrc, operands[1:])
        )
    if base == "v_cndmask_b32":
        *sources, mask = operands[1:]
        if any(re.match(r"\||-[vs|]|neg\(", text) for text in sources):
            return app(
                "Instr.cndmaskSign", dst, *map(sign_source, sources), scalar(mask)
            )
        return app("Instr.vcndmask", dst, *map(vsrc, sources), scalar(mask))
    if base == "v_fma_mix_f32":
        halves = found.pop("op_sel_hi", [0, 0, 0])
        uppers = found.pop("op_sel", [0, 0, 0])
        sources = []
        for text, half, upper in zip(operands[1:], halves, uppers, strict=True):
            # LLVM writes a negated constant as `neg(1.0)`.
            negated = re.fullmatch(r"-([vs].*)|neg\((.*)\)", text)
            negative = negated is not None
            chosen = f"(some {boolean(upper)})" if half else "none"
            source = vsrc(negated[1] or negated[2] if negated else text)
            sources.append(record(source=source, half=chosen, negative=boolean(negative)))  # fmt: skip
        return app("Instr.fmaMix", this_target, "false", dst, *sources)
    if base == "v_sub_f32":
        sources = [fsrc(operands[1]), fsrc(operands[2], flip=True)]
        return app("Instr.fop2", this_target, "(AMDGPU.FOp2.add)", dst, *sources)
    if base in FLOAT_2:
        operation = f"(AMDGPU.FOp2.{FLOAT_2[base]})"
        constructor = "Instr.fclamp2" if found.pop("clamp", False) else "Instr.fop2"
        return app(constructor, this_target, operation, dst, *map(fsrc, operands[1:]))
    ternary = {"v_max3_f32": "max3", "v_maximum3_f32": "maximum3"}
    if base in ("v_fma_f32", "v_fmamk_f32", "v_fmac_f32", *ternary):
        operation = f"(AMDGPU.FOp3.{ternary.get(base, 'fma')})"
        sources = operands[1:] + ([operands[0]] if base == "v_fmac_f32" else [])
        constructor = "Instr.fclamp3" if found.pop("clamp", False) else "Instr.fop3"
        return app(constructor, this_target, operation, dst, *map(fsrc, sources))
    if base == "v_div_scale_f32":
        sources = map(vsrc, operands[2:])
        return app("Instr.divScale", this_target, dst, scalar(operands[1]), *sources)
    if base in ("v_div_fmas_f32", "v_div_fixup_f32"):
        constructor = "divFmas" if base == "v_div_fmas_f32" else "divFixup"
        return app(f"Instr.{constructor}", this_target, dst, *map(vsrc, operands[1:]))
    if base in ("v_mad_u64_u32", "v_mad_i64_i32"):
        signed = boolean(base == "v_mad_i64_i32")
        sources = list(map(vsrc, operands[2:4]))
        if not register(operands[4]):
            addend = bits(int(operands[4], 0), 64)
            carry = scalar(operands[1])
            return app("Instr.madConst", signed, dst, carry, *sources, addend)
        sources.append(vector(operands[4]))
        return app(f"Instr.mad{base[6].upper()}64", dst, scalar(operands[1]), *sources)
    raise ValueError(f"no translation for {name}")


def run_lean(*arguments, text):
    """Exit status and output lines of DecodeDump.lean, with `text` in a file as last argument."""
    with tempfile.NamedTemporaryFile("w", suffix=".words") as file:
        file.write(text)
        file.flush()
        command = [
            "lake",
            "env",
            "lean",
            "--run",
            ROOT / "tests/amdgpu/DecodeDump.lean",
        ]
        result = subprocess.run(
            [*command, *arguments, file.name],
            cwd=ROOT / "lean",
            capture_output=True,
            text=True,
            check=False,
        )
    # A wrapper that queues Lean processes reports its waiting on stderr.
    errors = [line for line in result.stderr.splitlines() if line[:7] != "[guard]"]
    if errors or result.returncode not in (0, 1):
        raise RuntimeError(result.stderr or result.stdout)
    return result.returncode, result.stdout.splitlines()


def decode(target, words):
    return run_lean("program", target, text="\n".join(f"{word:08x}" for word in words))


def decode_cases(cases):
    """Decoder output for each (target, words), in one run of Lean."""
    lines = [
        f"{target} " + " ".join(f"{word:08x}" for word in words)
        for target, words in cases
    ]
    return run_lean("cases", text="\n".join(lines) + "\n")[1]


def compare(code_object):
    target = target_of(code_object)
    rows = disassemble(code_object)
    words = text_section(code_object)
    if words != [word for _, row, _ in rows for word in row]:
        raise ValueError("the disassembly and .text differ")
    status, lines = decode(target, words)
    if status:
        raise ValueError(lines[0])
    *lines, waits = lines
    if len(lines) != len(rows):
        raise ValueError(f"{len(lines)} decoded instructions, {len(rows)} disassembled")
    failures = 0
    for (offset, row, text), line in zip(rows, lines, strict=True):
        wanted = f"{offset} {len(row)} {expected(text, target)}"
        if normal(line) != normal(wanted):
            failures += 1
            print(f"{code_object}: {text}\n  Lean     {line}\n  expected {wanted}")
    print(
        f"{target} {code_object}: {len(rows)} instructions, {failures} differences, {waits}"
    )
    return failures + (waits != "missing wait states: []")


def normal(text):
    """Drop parentheses. Constructors come first and have a fixed arity, so nothing becomes equal."""
    return text.replace("(", "").replace(")", "")


def form(text):
    """An instruction without register numbers, constants and offsets."""
    name, _, rest = text.partition(" ")
    rest = re.sub(
        r"\b([vsa])\[(\d+):(\d+)\]",
        lambda m: f"{m[1]}[{int(m[3]) - int(m[2]) + 1}]",
        rest,
    )
    rest = re.sub(r"\b([vsa])\d+\b", r"\1", rest)
    rest = re.sub(r"(offset\d?|bitop3):\w+", r"\1:N", rest)
    if not name.startswith(("s_waitcnt", "s_nop")):
        rest = re.sub(
            r"(?<![\w:\[.])-?(0x[0-9a-f]+|\d+(\.\d+)?)(?![\w\].])", "const", rest
        )
    return f"{name} {re.sub(r'<.*>', '', rest).strip()}".strip()


def forms(code_objects):
    """One instruction of each form as `target words | text`, the input of test_decode_isa.py."""
    found = {}
    for code_object in code_objects:
        target = target_of(code_object)
        for _, words, text in disassemble(code_object):
            line = f"{target} {' '.join(f'{word:08x}' for word in words)} | {text}"
            found.setdefault((target, form(text)), re.sub(r"\s*<.*>", "", line))
    print("\n".join(found[key] for key in sorted(found)))


def inventory(code_objects):
    counts = collections.Counter(
        form(text)
        for code_object in code_objects
        for _, _, text in disassemble(code_object)
    )
    for name, count in sorted(counts.items()):
        print(f"{count:6} {name}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("code_objects", nargs="+", type=pathlib.Path)
    parser.add_argument("--inventory", action="store_true")
    parser.add_argument(
        "--forms", action="store_true", help="print one instance of each form"
    )
    arguments = parser.parse_args()
    if arguments.forms:
        forms(arguments.code_objects)
        return 0
    if arguments.inventory:
        inventory(arguments.code_objects)
        return 0
    return int(sum(compare(code_object) for code_object in arguments.code_objects) > 0)


if __name__ == "__main__":
    sys.exit(main())
