"""The rows of `isa_rows.py` that only use registers: 128-bit integers, `.f64`, the types of 16 bits and `.f32x2`,
conversions, division and `min.xorsign.abs`.

Each lane has 12 operand words in `v40` to `v51`, a predicate operand, and a word that says whether it takes part.
The expected results are computed here with Python integers and fractions. A NaN result may have any bits. `once_*`
rounds a number or an integer once. `clamp_*` takes the integer of a mode and clamps it. `ocppack_*` and `ocpunpack_*`
use the OCP byte formats on both targets.
"""

import math
import struct
from fractions import Fraction

PREFIX = "value_"
WORDS, RESULTS = 14, 6
OLD = 0xDEADBEEF
MASK = 2**128 - 1

# Exponent bits, fraction bits.
FORMATS = {"f16": (5, 10), "bf16": (8, 7), "f32": (8, 23), "f64": (11, 52)}
INTEGERS = {
    f"{sign}{bits}": (sign == "s", bits)
    for sign in "su"
    for bits in (8, 16, 32, 64, 128)
}


def kernel(name, code, lines):
    set_up = "; ".join(
        [f"v_mov_b32 v{40 + k}, %{k}" for k in range(WORDS)]
        + [f"v_mov_b32 v{54 + k}, {OLD:#x}" for k in range(4)]
        + ["s_mov_b64 s[32:33], -1", "s_mov_b64 s[34:35], -1", "s_mov_b64 s[26:27], exec",
           "v_cmp_ne_u32 s[30:31], 0, v52", "v_cmp_ne_u32 s[28:29], 0, v53", "s_nop 4",
           "s_mov_b64 exec, s[28:29]", "s_nop 15"]
    )  # fmt: skip
    finish = (
        "s_nop 15; s_mov_b64 exec, s[26:27]; s_nop 15; v_cndmask_b32 v58, 0, 1, s[32:33]; "
        "v_cndmask_b32 v59, 0, 1, s[34:35]; global_store_dwordx4 %14, v[54:57], off; "
        "global_store_dwordx2 %14, v[58:59], off offset:16; s_waitcnt vmcnt(0)"
    )
    inputs = ", ".join(f'"v"(r[{k}])' for k in range(WORDS))
    clobbers = ", ".join(
        [f'"v{k}"' for k in range(40, 170)]
        + [f'"s{k}"' for k in range(26, 100)]
        + ['"vcc"', '"scc"', '"memory"']
    )
    return f"""__global__ void {name}(const uint32_t* in, uint32_t* out) {{
  const uint32_t place = 64 * blockIdx.x + threadIdx.x;
  uint32_t r[{WORDS}];
  for (uint32_t k = 0; k < {WORDS}; ++k) r[k] = in[{WORDS} * place + k];
  out += {RESULTS} * place;
  asm volatile(
{lines(f"{set_up}; {code}; {finish}")}
    :: {inputs}, "v"(out) : {clobbers});
}}
"""


# Values are ("nan",), ("inf", negative) and ("number", negative, magnitude).


def decode(kind, code):
    exponent_bits, fraction_bits = FORMATS[kind]
    negative = bool(code >> (exponent_bits + fraction_bits) & 1)
    exponent = code >> fraction_bits & (2**exponent_bits - 1)
    fraction = code & (2**fraction_bits - 1)
    if exponent == 2**exponent_bits - 1:
        return ("nan",) if fraction else ("inf", negative)
    bias = 2 ** (exponent_bits - 1) - 1
    significand = fraction + (2**fraction_bits if exponent else 0)
    scale = max(exponent, 1) - bias - fraction_bits
    return ("number", negative, significand * Fraction(2) ** scale)


def rounded(kind, value):
    """One rounding to nearest even."""
    if value[0] != "number" or value[2] == 0:
        return value
    exponent_bits, fraction_bits = FORMATS[kind]
    bias = 2 ** (exponent_bits - 1) - 1
    magnitude = value[2]
    exponent = magnitude.numerator.bit_length() - magnitude.denominator.bit_length()
    if Fraction(2) ** exponent > magnitude:
        exponent -= 1
    step = Fraction(2) ** (max(exponent, 1 - bias) - fraction_bits)
    result = round(magnitude / step) * step
    if result >= Fraction(2) ** (bias + 1):
        return ("inf", value[1])
    return ("number", value[1], result)


def order(value):
    if value[0] == "inf":
        return (-1 if value[1] else 1, 0)
    return (0, -value[2] if value[1] else value[2])


def number(signed, zero_negative):
    return (
        ("number", signed < 0, abs(signed)) if signed else ("number", zero_negative, 0)
    )


def add(a, b):
    if "nan" in (a[0], b[0]) or (a[0] == b[0] == "inf" and a[1] != b[1]):
        return ("nan",)
    if a[0] == "inf" or b[0] == "inf":
        return a if a[0] == "inf" else b
    return number(order(a)[1] + order(b)[1], a[1] and b[1])


def multiply(a, b):
    if "nan" in (a[0], b[0]):
        return ("nan",)
    negative = a[1] != b[1]
    if "inf" in (a[0], b[0]):
        zero = any(x[0] == "number" and x[2] == 0 for x in (a, b))
        return ("nan",) if zero else ("inf", negative)
    return ("number", negative, a[2] * b[2])


def opposite(value):
    return value if value[0] == "nan" else (value[0], not value[1], *value[2:])


def clamped(value):
    """`.sat`, or `None` for a NaN, which PTX leaves open."""
    if value[0] == "nan":
        return None
    zero, one = ("number", False, Fraction(0)), ("number", False, Fraction(1))
    return max(min(value, one, key=order), zero, key=order)


def arithmetic(operation, kind, saturate, a, b, c):
    """The exact result, clamped with `.sat` and rounded once, or `None` if any result is right."""
    if operation == "add":
        exact = add(a, b)
    elif operation == "sub":
        exact = add(a, opposite(b))
    elif operation == "mul":
        exact = multiply(a, b)
    else:
        exact = add(multiply(a, b), c)
    if saturate:
        exact = clamped(exact)
    return exact and rounded(kind, exact)


def divided(kind, saturate, p, q):
    """The exact quotient, clamped with `.sat` and rounded once, or `None` if any result is right."""
    negative = p[1:2] != q[1:2]
    if "nan" in (p[0], q[0]) or p[0] == q[0] == "inf" or p[2:] == q[2:] == (0,):
        exact = ("nan",)
    elif p[0] == "inf" or q[0] == "number" and q[2] == 0:
        exact = ("inf", negative)
    elif q[0] == "inf":
        exact = ("number", negative, Fraction(0))
    else:
        exact = ("number", negative, Fraction(p[2]) / q[2])
    if saturate:
        exact = clamped(exact)
    return exact and rounded(kind, exact)


def check_division(name, words, results):
    kind, *form = name.split("_")[1:]
    base = kind.removesuffix("x2")
    size = {"f64": 2, "f32x2": 2}.get(kind, 1)
    if any(word != OLD for word in results[size:4]):
        return False
    found = elements(kind, results[:2] + [0] * 4)
    for (a, b, _), (code, *_) in zip(elements(kind, words), found, strict=True):
        value = divided(base, bool(form), decode(base, a), decode(base, b))
        if value is not None and not same_value(decode(base, code), value, bool(form)):
            return False
    return True


def same_value(value, expected, any_zero):
    if any_zero and "nan" not in (value[0], expected[0]):
        return order(value) == order(expected)
    return value == expected


COMPARE = {
    "eq": lambda p, q: p == q, "ne": lambda p, q: p != q, "lt": lambda p, q: p < q, "le": lambda p, q: p <= q,
    "gt": lambda p, q: p > q, "ge": lambda p, q: p >= q, "num": lambda p, q: True, "nan": lambda p, q: False,
}  # fmt: skip


def elements(kind, words):
    """The codes of the operands `a`, `b` and `c`, for each element of the type."""
    if kind == "f64":
        return [[words[2 * k] | words[2 * k + 1] << 32 for k in range(3)]]
    if kind == "f32x2":
        return [[words[2 * k + part] for k in range(3)] for part in range(2)]
    if kind.endswith("x2"):
        return [[words[2 * k] >> shift & 0xFFFF for k in range(3)] for shift in (0, 16)]
    return [[words[2 * k] & (0xFFFFFFFF if kind == "f32" else 0xFFFF) for k in range(3)]]  # fmt: skip


def check_float(name, words, results):
    operation, *rest = name.split("_")
    if operation == "setp":
        kind, compare, form = rest
    else:
        kind, saturate = rest[0], rest[1:] == ["sat"]
    base = kind.removesuffix("x2")
    operands = elements(kind, words)
    if operation == "setp":
        held = []
        for a, b, _ in operands:
            p, q = decode(base, a), decode(base, b)
            unordered = "nan" in (p[0], q[0])
            held.append(
                form == "unordered" if unordered else COMPARE[compare](order(p), order(q))
            )  # fmt: skip
        return results[4:] == [held[0], held[1] if len(held) == 2 else not held[0]]
    size = {"f64": 2, "f32x2": 2}.get(kind, 1)
    if any(word != OLD for word in results[size:4]):
        return False
    found = [codes[0] for codes in elements(kind, [results[0], results[1]] + [0] * 4)]
    for (a, b, c), code in zip(operands, found, strict=True):
        p, q = decode(base, a), decode(base, b)
        if operation in ("min", "max"):
            if (
                kind == "f32x2"
            ):  # `v_min_f32` and `v_max_f32`: any zero, and NaN operands are left open.
                choose = min if operation == "min" else max
                if "nan" not in (p[0], q[0]) and order(decode(base, code)) != choose(order(p), order(q)):  # fmt: skip
                    return False
                continue
            if p[0] == "nan" or q[0] == "nan":
                expected = b if p[0] == "nan" else a
            else:
                other = order(q) < order(p) if operation == "min" else order(q) > order(p)  # fmt: skip
                expected = b if other else a
            if code != expected:
                return False
            continue
        value = arithmetic(operation, base, saturate, p, q, decode(base, c))
        if value is not None and not same_value(decode(base, code), value, saturate):
            return False
    return True


CONVERSIONS = ("unary", "integer", "float", "byte", "minabs", "packbytes", "unpackbytes")  # fmt: skip

ROUNDINGS = ("rni", "rzi", "rmi", "rpi")

# The FP8 format of a target: bias, largest number, and the code of a NaN without its sign bit.
BYTES = {"gfx942": (8, 240, None), "gfx950": (7, 448, 0x7F)}


def integral(mode, value):
    if mode == "rni":
        return round(value)
    if mode == "rzi":
        return math.trunc(value)
    return math.floor(value) if mode == "rmi" else math.ceil(value)


def near(exact, negative):
    """The binary32 number next to `exact`, and its neighbours."""
    middle = rounded("f32", ("number", negative, exact))
    if middle[0] == "inf" or exact == 0:
        return [middle]
    exponent = math.floor(math.log2(exact)) if middle[2] else -126
    step = Fraction(2) ** (max(exponent, -126) - 23)
    found = [middle] + [("number", negative, max(middle[2] + k * step, Fraction(0))) for k in (-1, 1)]  # fmt: skip
    # Results below the normal range may be flushed.
    return found + ([("number", negative, Fraction(0))] if exact < Fraction(2) ** -126 else [])  # fmt: skip


def approximate(function, x):
    """The binary32 results within one unit of the exact one, or `None` where the documents leave it open."""
    if x[0] != "number" or x[2] < Fraction(2) ** -126:
        return None
    value = -x[2] if x[1] else Fraction(x[2])
    if function == "rcp":
        return near(1 / abs(value), x[1])
    if function == "ex2":
        if value >= 129:
            return [("inf", False)]
        return near(Fraction(2.0 ** float(max(value, -1000))), False)
    if x[1] or function == "lg2" and value == 1:
        return None
    if function == "lg2":
        exact = Fraction(math.log2(value))
        return near(abs(exact), exact < 0)
    root = math.sqrt(value)
    return near(Fraction(root if function == "sqrt" else 1 / root), False)


def unary_results(operation, x):
    """The binary32 results that are allowed, or `None` for any."""
    if operation == "copy" or operation in ROUNDINGS and x[0] != "number":
        return [x]
    if operation in ROUNDINGS:
        value = integral(operation, -x[2] if x[1] else Fraction(x[2]))  # fmt: skip
        return [number(value, x[1]) if value else ("number", x[1], 0)]
    return approximate(operation, x)


def decode_byte(target, code):
    bias, _, nan = BYTES[target]
    if (code == 0x80 and nan is None) or (nan is not None and code & 0x7F == nan):
        return ("nan",)
    exponent, fraction = code >> 3 & 15, code & 7
    significand = fraction + (8 if exponent else 0)
    return ("number", bool(code >> 7), significand * Fraction(2) ** (max(exponent, 1) - bias - 3))  # fmt: skip


def saturated_byte(target, value):
    bias, largest, _ = BYTES[target]
    signed = order(value)
    exact = Fraction(largest) * signed[0] if signed[0] else Fraction(max(-largest, min(largest, signed[1])))  # fmt: skip
    if exact == 0:
        return exact
    exponent = max(math.floor(math.log2(abs(exact))), 1 - bias)
    step = Fraction(2) ** (exponent - 3)
    return round(exact / step) * step


def check_conversion(target, name, words, results):
    operation, *form = name.split("_")
    two = operation == "byte" and form[1] == "64" or operation == "minabs" and form == ["f64"] or form[-1:] == ["f32x2"]  # fmt: skip
    if any(word != OLD for word in results[2 if two else 1 : 4]):
        return False
    result = results[0]
    if operation == "byte":
        value = words[0] & 0xFF
        value -= 0x100 * (form[0] == "s8" and value >> 7)
        bits = int(form[1])
        found = result | results[1] << 32 if two else result
        return (found - value) % 2**bits == 0
    if operation == "packbytes":
        for shift, word in ((8, words[0]), (0, words[2])):
            operand = decode("f32", word)
            if operand[0] != "nan":
                found = decode_byte(target, result >> shift & 0xFF)
                if found[0] == "nan" or order(found)[1] != saturated_byte(target, operand):  # fmt: skip
                    return False
        return result >> 16 == OLD >> 16
    if operation == "unpackbytes":
        for shift in (0, 8):
            code = words[0] >> shift & 0xFF
            expected = decode("f16", code << 8) if form else decode_byte(target, code)
            if decode("f16", result >> 2 * shift & 0xFFFF) != expected:
                return False
        return True
    if operation == "integer":
        mode, kind, type_ = form
        bits, signed = int(type_[1:]), type_[0] == "s"
        low, high = (-(2 ** (bits - 1)), 2 ** (bits - 1) - 1) if signed else (0, 2**bits - 1)  # fmt: skip
        x = decode(kind, elements(kind, words)[0][0])
        if x[0] == "nan":
            value = 0
        elif x[0] == "inf":
            value = low if x[1] else high
        else:
            value = max(low, min(high, integral(mode, Fraction(order(x)[1]))))
        return result == value % 2**32
    if operation == "float":
        value = words[0] - 2**32 * (form[0] == "s32" and words[0] >> 31)
        expected = rounded(form[1], number(Fraction(value), False))
        return decode(form[1], elements(form[1], [result] + [0] * 5)[0][0]) == expected
    if operation == "minabs":
        kind, base = form[0], form[0].removesuffix("x2")
        found = elements(kind, results[:2] + [0] * 4)
        for (a, b, _), (code, *_) in zip(elements(kind, words), found, strict=True):
            p, q, value = decode(base, a), decode(base, b), decode(base, code)
            if "nan" in (p[0], q[0]):
                continue
            smallest = min(order((*p[:1], False, *p[2:])), order((*q[:1], False, *q[2:])))  # fmt: skip
            if value[0] == "nan" or value[1] != (p[1] != q[1]) or order((*value[:1], False, *value[2:])) != smallest:  # fmt: skip
                return False
        return True
    source, target_kind = form[1:]
    base, kind = source.removesuffix("x2"), target_kind.removesuffix("x2")
    found = elements(target_kind, results[:2] + [0] * 4)
    for (a, *_), (code, *_) in zip(elements(source, words), found, strict=True):
        allowed = unary_results(form[0], decode(base, a))
        if allowed is None:
            continue
        value = decode(kind, code)
        if not any(value == rounded(kind, candidate) for candidate in allowed):
            return False
    return True


ONCE = (
    "modify",
    "reciprocal",
    "root",
    "max3",
    "once",
    "integral",
    "clamp",
    "ocppack",
    "ocpunpack",
)

# The OCP byte formats: exponent bits, fraction bits, bias and the largest finite number.
OCP = {"e4m3": (4, 3, 7, 448), "e5m2": (5, 2, 15, 57344)}


def bounds(type_):
    signed, bits = INTEGERS[type_]
    return (-(2 ** (bits - 1)), 2 ** (bits - 1) - 1) if signed else (0, 2**bits - 1)


def read_integer(type_, words):
    signed, bits = INTEGERS[type_]
    value = joined(words[:4]) % 2**bits
    return value - 2**bits if signed and value >> (bits - 1) else value


def decode_ocp(kind, code):
    exponent_bits, fraction_bits, bias, _ = OCP[kind]
    exponent = code >> fraction_bits & (2**exponent_bits - 1)
    fraction = code & (2**fraction_bits - 1)
    if kind == "e4m3" and code & 0x7F == 0x7F:
        return ("nan",)
    if kind == "e5m2" and exponent == 31:
        return ("nan",) if fraction else ("inf", bool(code >> 7))
    significand = fraction + (2**fraction_bits if exponent else 0)
    scale = max(exponent, 1) - bias - fraction_bits
    return ("number", bool(code >> 7), significand * Fraction(2) ** scale)


def saturated_ocp(kind, value):
    _, fraction_bits, bias, largest = OCP[kind]
    sign, magnitude = order(value)
    exact = Fraction(sign * largest) if sign else Fraction(max(-largest, min(largest, magnitude)))  # fmt: skip
    if exact == 0:
        return exact
    size = abs(exact)
    exponent = size.numerator.bit_length() - size.denominator.bit_length()
    exponent -= Fraction(2) ** exponent > size
    step = Fraction(2) ** (max(exponent, 1 - bias) - fraction_bits)
    return round(exact / step) * step


def check_double_quotient(p, q, value):
    """`QuotientExpected`: within `2 ^ -53 + 2 ^ -100` of the exact quotient, and then rounded where it is denormal."""
    special = any(x[0] != "number" or x[2] == 0 for x in (p, q))
    if special:
        return value == divided("f64", False, p, q)
    exact = Fraction(p[2]) / q[2]
    negative = p[1] != q[1]
    unit = Fraction(2) ** -53 + Fraction(2) ** -100
    low, high = (rounded("f64", ("number", False, exact * (1 + k * unit))) for k in (-1, 1))  # fmt: skip
    if value[0] == "nan" or value[1] != negative:
        return False
    size = order((value[0], False, *value[2:]))
    return order(low) <= size <= order(high)


def check_once(name, words, results):
    operation, *form = name.split("_")
    written = {"f64": 2, "s64": 2, "u64": 2, "s128": 4, "u128": 4}.get(form[-1], 1)
    if any(word != OLD for word in results[written:4]):
        return False
    code = joined(results[:written])
    if operation == "reciprocal":
        a = elements("f64", words)[0][0]
        one = ("number", False, Fraction(1))
        return check_double_quotient(one, decode("f64", a), decode("f64", code))
    if operation == "root":
        # The manual gives an error below 2 ^ 29 units, for numbers in the normal range.
        x, value = decode("f64", elements("f64", words)[0][0]), decode("f64", code)
        if x[0] != "number" or not Fraction(2) ** -1022 <= x[2] <= Fraction(2) ** 1022:
            return True
        if form[0] != "rcp" and x[1]:
            return value[0] == "nan"
        # The square of the result, relative to the exact one.
        power = 1 if form[0] == "rcp" else 2
        exact = x[2] if form[0] == "sqrt" else 1 / x[2]
        error = abs(value[2] ** power / exact - 1)
        return value[1] == x[1] and error <= power * Fraction(2) ** -23 * (1 + Fraction(1, 2**20))  # fmt: skip
    if operation == "modify":
        source, mode, sat, result = form
        x = decode(source, elements(source, words)[0][0])
        if mode != "none":
            x = unary_results(mode, x)[0]
        if sat == "sat":
            if x[0] == "nan":
                return True
            zero, one = ("number", False, Fraction(0)), ("number", False, Fraction(1))
            x = max(min(x, one, key=order), zero, key=order)
        found = decode(result, code % 2 ** (1 + sum(FORMATS[result])))
        return same_value(found, rounded(result, x), sat == "sat" or mode != "none")
    if operation == "max3":
        base = form[0].removesuffix("x2")
        found = elements(form[0], results[:2] + [0] * 4)
        for operands, (result, *_) in zip(elements(form[0], words), found, strict=True):
            read = [decode(base, operand) for operand in operands]
            if all(value[0] != "nan" for value in read):
                value = decode(base, result)
                if value[0] == "nan" or order(value) != max(map(order, read)):
                    return False
        return True
    if operation == "ocppack":
        for shift, word in ((8, words[0]), (0, words[2])):
            operand = decode("f32", word)
            if operand[0] != "nan":
                found = decode_ocp(form[0], results[0] >> shift & 0xFF)
                if found[0] != "number" or order(found)[1] != saturated_ocp(form[0], operand):  # fmt: skip
                    return False
        return results[0] >> 16 == OLD >> 16
    if operation == "ocpunpack":
        for shift in (0, 8):
            expected = decode_ocp(form[0], words[0] >> shift & 0xFF)
            if expected[0] != "nan" and decode("f16", results[0] >> 2 * shift & 0xFFFF) != expected:  # fmt: skip
                return False
        return True
    if operation == "once":
        source, target_kind = form
        if source in INTEGERS:
            value = number(Fraction(read_integer(source, words)), False)
        else:
            value = decode(source, elements(source, words)[0][0])
        size = 1 + sum(FORMATS[target_kind])
        return decode(target_kind, code % 2**size) == rounded(target_kind, value)
    mode, kind = form[:2]
    x = decode(kind, elements(kind, words)[0][0])
    if operation == "integral":
        return decode("f64", code) == unary_results(mode, x)[0]
    low, high = bounds(form[2])
    if x[0] == "nan":
        value = 0
    elif x[0] == "inf":
        value = low if x[1] else high
    else:
        value = max(low, min(high, integral(mode, Fraction(order(x)[1]))))
    return code == value % 2 ** (32 * written)


def encode_double(value):
    code = struct.unpack("<Q", struct.pack("<d", value))[0]
    return [code & 0xFFFFFFFF, code >> 32]


def math_range(function, x):
    """The exact result and the error that `MathNearExpected` allows, or a special result, or `None`."""
    if x[0] == "nan":
        return ("nan",) if function == "tanh" else None
    if x[0] == "inf":
        if function == "tanh":
            return (-1.0 if x[1] else 1.0), 2.0**-12
        if function == "exp":
            return ("number", False, Fraction(0)) if x[1] else x
        if x[1]:
            return None
        return ("number", False, Fraction(0)) if function == "rsqrt" else x
    value = -float(x[2]) if x[1] else float(x[2])
    if function == "tanh":
        return math.tanh(value), 2.0**-12 * abs(math.tanh(value)) + 2.0**-148
    if function == "exp":
        if value > 88 or value < -(2.0**20):
            return None
        return math.exp(value), (abs(value) + 1) * 2.0**-22 * math.exp(value) + 2.0**-126  # fmt: skip
    if value == 0:
        return {"sqrt": x, "rsqrt": ("inf", x[1])}.get(function, ("inf", True))
    if value < 0:
        return None
    if function in ("lg2", "log"):
        exact, scale = (math.log2(value), -22) if function == "lg2" else (math.log(value), -21)  # fmt: skip
        return exact, 2.0**scale * abs(exact) + 2.0**-125
    exact = math.sqrt(value) if function == "sqrt" else 1 / math.sqrt(value)
    return exact, 2.0**-23 * exact


def check_math(name, words, results):
    _, function, kind = name.split("_")
    if any(word != OLD for word in results[1:4]):
        return False
    base = kind.removesuffix("x2")
    found = elements(kind, results[:2] + [0] * 4)
    for (a, *_), (code, *_) in zip(elements(kind, words), found, strict=True):
        allowed, value = math_range(function, decode(base, a)), decode(base, code)
        if allowed is None:
            continue
        if isinstance(allowed[0], str):
            good = value == allowed
        else:
            exact, error = allowed
            # The computation here has an error below 2 ^ -50.
            error += 2.0**-50 * abs(exact)
            low, high = (Fraction(exact) + side * Fraction(error) for side in (-1, 1))
            ends = [rounded(base, number(end, False)) for end in (low, high)]
            good = value[0] != "nan" and order(ends[0]) <= order(value) <= order(ends[1])  # fmt: skip
        if not good:
            return False
    return True


def check_saturated(name, words, results):
    _, source, kind = name.split("_")
    bits = int(source[1:])
    value = joined(words[:4]) % 2**bits
    positive = value != 0 and not (source[0] == "s" and value >> (bits - 1))
    one = {"f16": 0x3C00, "bf16": 0x3F80, "f32": 0x3F800000, "f64": 0x3FF00000}[kind]
    expected = [one if positive else 0, OLD, OLD, OLD]
    if kind == "f64":
        expected = [0, one if positive else 0, OLD, OLD]
    return results[:4] == expected


def random_once(name, words, generator):
    """Operands near the middle between two results, near the ends of the integer types, and denormal results."""
    operation, *form = name.split("_")
    if operation == "once" and form[0] in INTEGERS:
        bits = INTEGERS[form[0]][1]
        value = generator.getrandbits(generator.randrange(1, 26))
        value = (value << generator.randrange(max(bits - 8, 1))) + generator.randrange(-1, 2)  # fmt: skip
        size = max(bits, 64)
        value = (
            value % 2**size if generator.randrange(3) else generator.getrandbits(size)
        )
        value = -value % 2**size if generator.randrange(2) else value
        words[: size // 32] = [value >> 32 * k & 0xFFFFFFFF for k in range(size // 32)]
        return True
    if operation == "ocpunpack":
        return True
    if generator.randrange(4) == 0:
        return False
    sign = generator.choice((-1, 1))
    if operation == "ocppack":
        _, fraction_bits, bias, _ = OCP[form[0]]
        for place in (0, 2):
            exponent = generator.randrange(-bias - fraction_bits - 2, bias + 3)
            steps = generator.randrange(2 ** (fraction_bits + 2)) + generator.choice((-1, 0, 1)) / 2**10  # fmt: skip
            value = sign * steps * 2.0 ** (exponent - fraction_bits)
            words[place] = struct.unpack("<I", struct.pack("<f", value))[0]
        return True
    if operation == "once":
        exponent_bits, fraction_bits = FORMATS[form[1]]
        bias = 2 ** (exponent_bits - 1) - 1
        exponent = generator.randrange(-bias - fraction_bits - 3, bias + 3)
        steps = 2 ** (fraction_bits + 1) + generator.getrandbits(fraction_bits + 1)
        value = steps * 2.0**-fraction_bits + generator.choice((-1, 0, 1)) * 2.0 ** -generator.randrange(20, 50)  # fmt: skip
        words[:2] = encode_double(sign * value * 2.0**exponent)
        return True
    if operation == "modify" and form[0] == "f64" and form[3] != "f64":
        return random_once(f"once_f64_{form[3]}", words, generator)
    if operation in ("clamp", "integral") and form[1] == "f64":
        wide = form[-1] in ("s128", "u128")
        bits = generator.randrange(1, 132 if wide else 68)
        value = float(generator.getrandbits(bits)) + generator.choice((-1, -0.5, 0, 0.25, 0.5, 0.75, 1))  # fmt: skip
        if generator.randrange(3) == 0:
            edge = 2.0 ** generator.choice(
                (127, 128) if wide else (7, 8, 15, 16, 31, 32, 63, 64)
            )
            value = generator.choice((edge, edge - 1, edge - 0.5, edge + 0.5, edge + 1, math.nextafter(edge, 0)))  # fmt: skip
        words[:2] = encode_double(sign * value)
        return True
    if operation == "clamp" and form[1] in ("f32", "bf16"):
        exponent = 127 + generator.randrange(
            -2, 128 if form[2] in ("s128", "u128") else 67
        )
        words[0] = (sign < 0) << 31 | exponent << 23 | generator.getrandbits(23)
        words[0] >>= 0 if form[1] == "f32" else 16
        return True
    return False


def encode_value(kind, value):
    """The code of a number of the type."""
    exponent_bits, fraction_bits = FORMATS[kind]
    bias = 2 ** (exponent_bits - 1) - 1
    sign = value[1] << (exponent_bits + fraction_bits)
    if value[0] == "inf":
        return sign | (2**exponent_bits - 1) << fraction_bits
    magnitude = Fraction(value[2])
    if magnitude < Fraction(2) ** (1 - bias):
        return sign | int(magnitude * Fraction(2) ** (bias - 1 + fraction_bits))
    exponent = magnitude.numerator.bit_length() - magnitude.denominator.bit_length()
    exponent -= Fraction(2) ** exponent > magnitude
    fraction = int(magnitude * Fraction(2) ** (fraction_bits - exponent)) - 2**fraction_bits  # fmt: skip
    return sign | (exponent + bias) << fraction_bits | fraction


def random_middle(name, generator):
    """Three operands of each element whose exact result is a number in the middle between two results, or next to one."""
    operation, kind, *_ = name.split("_")
    base = kind.removesuffix("x2")
    exponent_bits, fraction_bits = FORMATS[base]
    bias = 2 ** (exponent_bits - 1) - 1
    bits = fraction_bits + 1

    if operation == "div":
        # A quotient with one bit more than a result, in the denormal range too.
        divisor = generator.getrandbits(bits) | 2 ** (bits - 1)
        few = generator.randrange(1, bits + 1) if generator.randrange(2) else bits
        middle = 2 * generator.getrandbits(few) + 1
        shift = generator.randrange(-bias - fraction_bits + 1, bias - 2 * bits) // 2
        q = ("number", bool(generator.randrange(2)), divisor * Fraction(2) ** -shift)
        exact = middle * divisor * Fraction(2) ** generator.choice((-shift, -shift - 1, -2 * shift))  # fmt: skip
        p = rounded(base, ("number", bool(generator.randrange(2)), exact))
        if generator.randrange(3) == 0:  # The smallest results.
            exact = q[2] * middle * Fraction(2) ** (-bias - fraction_bits)
            p = rounded(base, ("number", p[1], exact))
        return [p, rounded(base, q), q]
    # An odd product with one bit more than a result, and a summand far below it.
    a = generator.getrandbits(generator.randrange(1, bits)) | 1
    b = generator.randrange(2**bits // a + 1, 2 ** (bits + 1) // a) | 1
    b -= 2 * (a * b >= 2 ** (bits + 1))
    top = generator.randrange(2, bias - bits - 1)
    first = generator.randrange(-(top // 2), top // 2 + 1)
    c = Fraction(2) ** generator.randrange(-bias - fraction_bits + 1, top - 2)
    signs = [bool(generator.randrange(2)) for _ in range(3)]
    values = (a * Fraction(2) ** first, b * Fraction(2) ** (top - first), c)
    return [rounded(base, ("number", sign, value)) for sign, value in zip(signs, values, strict=True)]  # fmt: skip


def joined(words):
    return sum(word << 32 * k for k, word in enumerate(words))


def check_narrow(name, words, results):
    operation, type_ = name.split("_")[1:]
    signed, bits = INTEGERS[type_]
    a, b = (words[k] % 2**bits for k in (0, 4))
    x, y = (v - 2**bits if signed and v >> (bits - 1) else v for v in (a, b))
    expected = {
        "add": x + y, "sub": x - y, "mullo": x * y, "mulhi": x * y >> bits, "min": min(x, y), "max": max(x, y),
        "maxrelu": max(x, y, 0), "and": a & b, "or": a | b, "xor": a ^ b,
    }[operation]  # fmt: skip
    return (results[0] - expected) % 2**bits == 0 and results[1:4] == [OLD] * 3


def signed_quad(value):
    return value - 2**128 if value >> 127 else value


def check_quad(name, words, results):
    operation, *form = name.split("_")
    a, b, c = joined(words[:4]), joined(words[4:8]), joined(words[8:12])
    signed = form[-1:] == ["s"]
    read = signed_quad if signed else int
    x, y = read(a), read(b)
    flag = bool(words[12])
    if operation == "setp":
        return results[4] == COMPARE[form[0]](x, y)
    if operation == "carry":
        exact = a - b - flag if form == ["sub"] else a + b + flag
        carry = exact < 0 or exact > MASK
        return joined(results[:4]) == exact & MASK and results[4] == carry
    if operation == "popc":
        return results[0] == a.bit_count() and results[1:4] == [OLD] * 3
    if operation in ("clz", "bfind", "shiftamt"):
        value = ~a & MASK if signed and a >> 127 else a
        top = value.bit_length() - 1
        if operation == "clz":
            expected = 127 - top
        elif top < 0:
            expected = 2**32 - 1
        else:
            expected = 127 - top if operation == "shiftamt" else top
        return results[0] == expected and results[1:4] == [OLD] * 3
    position, length = words[4] & 255, words[5] & 255
    if operation == "bfe":
        # The pseudocode of the PTX ISA, with 127 as the highest bit.
        sign = signed and length and a >> min(position + length - 1, 127) & 1
        expected = sum(
            (a >> position + k & 1 if k < length and position + k <= 127 else bool(sign))
            << k
            for k in range(128)
        )  # fmt: skip
    elif operation == "bfi":
        position, length = words[8] & 255, words[9] & 255
        field = ((1 << length) - 1) << position & MASK
        expected = b & ~field | a << position & field
    else:
        expected = {
            "add": lambda: a + b, "sub": lambda: a - b, "mullo": lambda: a * b, "mad": lambda: a * b + c,
            "neg": lambda: -a, "shl": lambda: a << min(words[4], 128), "shr": lambda: x >> min(words[4], 128),
            "brev": lambda: int(f"{a:0128b}"[::-1], 2), "selp": lambda: a if flag else b,
            "mulhi": lambda: x * y >> 128, "min": lambda: min(x, y), "max": lambda: max(x, y),
            "maxrelu": lambda: max(x, y, 0), "abs": lambda: abs(x),
        }[operation]()  # fmt: skip
    return joined(results[:4]) == expected & MASK


def check_cell(name, words, results):
    """The integer of the source type, read again by the result type, in all words of its register."""
    _, source, result, register = name.split("_")
    value = read_integer(source, words) % 2**128
    expected = read_integer(result, [value >> 32 * k & 0xFFFFFFFF for k in range(4)])
    count = int(register) // 32
    return joined(results[:count]) == expected % 2 ** int(register) and results[
        count:4
    ] == [OLD] * (4 - count)


def random_lane(name, generator):
    words = [generator.getrandbits(32) for _ in range(WORDS)]
    words[12], words[13] = generator.randrange(2), int(generator.random() < 0.9)
    if name.startswith("quad"):
        for first in (0, 4, 8):
            choice = generator.randrange(4)
            if choice == 0:  # A short number, or its complement.
                value = generator.getrandbits(generator.randrange(1, 129))
                value ^= MASK * generator.randrange(2)
                words[first : first + 4] = [value >> 32 * k & 0xFFFFFFFF for k in range(4)]  # fmt: skip
            elif choice == 1:  # Words of zeros and ones, for long carries.
                words[first : first + 4] = [generator.choice((0, 1, 2**31, 2**32 - 1)) for _ in range(4)]  # fmt: skip
        if generator.randrange(3) == 0:
            top = generator.randrange(4)
            words[4:8] = words[:4]
            words[4 + top] ^= generator.randrange(2) << generator.randrange(32)
        operation = name.split("_")[1]
        if operation in ("shl", "shr", "bfe") and generator.randrange(4):
            words[4], words[5] = generator.randrange(140), generator.randrange(140)
        if operation == "bfi" and generator.randrange(4):
            words[8], words[9] = generator.randrange(140), generator.randrange(140)
        return words
    if name.startswith("cell"):  # Both signs at every width.
        for k in range(4):
            words[k] = generator.choice((0, 0x7F, 0x80, 0x7FFF, 0x8000, 2**31, 2**32 - 1, words[k]))  # fmt: skip
        return words
    if name.startswith("narrow"):
        for k in (0, 4):
            edge = generator.choice((0, 1, 0x7F, 0x80, 0xFF, 0x7FFF, 0x8000, 0xFFFF))
            if generator.randrange(3) == 0:
                words[k] = words[k] & ~0xFFFF | edge
        return words
    if name.startswith("sat"):
        for k in range(4):
            words[k] = generator.choice((0, 0, 1, 2**31, 0x80, 0x100, 0x8000, 0x10000, words[k]))  # fmt: skip
        return words
    if name.startswith("math") and generator.randrange(2):
        kind = name.rpartition("_")[2]
        value = generator.choice((-1, 1)) * 2.0 ** generator.uniform(-24, 7)
        if name.startswith("math_tanh") and generator.randrange(2):
            value = generator.choice((-1, 1)) * generator.uniform(0.15, 10.5)
        code = struct.unpack("<I", struct.pack("<f", value))[0]
        if kind == "f32":
            words[0] = code
        else:
            half = code >> 16
            if kind.startswith("f16"):
                half = struct.unpack("<H", struct.pack("<e", value))[0]
            words[0] = half | half << 16
        return words
    if name.startswith(ONCE) and random_once(name, words, generator):
        return words
    if name.startswith(("float", "byte", "unpackbytes")):
        words[0] >>= generator.randrange(32)
        words[0] = -words[0] % 2**32 if generator.randrange(2) else words[0]
        return words
    kind = "f32" if name == "packbytes" or name.startswith("ocppack") else None
    kind = kind or next(
        part for part in name.split("_") if part.removesuffix("x2") in FORMATS
    )
    base = kind.removesuffix("x2")
    exponent_bits, fraction_bits = FORMATS[base]
    width = 1 + exponent_bits + fraction_bits
    top = (2**exponent_bits - 1) << fraction_bits
    middle = (2 ** (exponent_bits - 1) - 1) << fraction_bits
    special = (0, 1, 2**fraction_bits, top - 1, top, top + 1, middle, middle - 1)

    def code():
        choice = generator.randrange(8)
        if choice == 0:
            value = generator.choice(special)
        elif choice < 5:  # Near 1, so that sums cancel and round.
            value = middle + ((generator.randrange(8) - 4) << fraction_bits) + generator.getrandbits(fraction_bits)  # fmt: skip
        else:
            value = generator.getrandbits(width - 1)
        return value | generator.randrange(2) << (width - 1)

    codes = [[code(), code()] for _ in range(3)]
    for pair in codes[1:]:
        if generator.randrange(6) == 0:
            pair[:] = codes[0]
    if name.startswith(("div", "fma")) and generator.randrange(2):
        for part in range(2):
            for pair, value in zip(codes, random_middle(name, generator), strict=True):
                pair[part] = encode_value(base, value)
    for k, (low, high) in enumerate(codes):
        if base == "f64":
            words[2 * k], words[2 * k + 1] = low & 0xFFFFFFFF, low >> 32
        elif base == "f32":
            words[2 * k], words[2 * k + 1] = low, high
        else:
            words[2 * k] = low | high << 16
    return words


def run(lanes, name, target, execute):
    """`execute` takes the operand bytes and returns the result bytes."""
    data = execute(struct.pack(f"<{WORDS * len(lanes)}I", *(word for words in lanes for word in words)))  # fmt: skip
    compared, wrong = 0, []
    for place, results in enumerate(struct.iter_unpack(f"<{RESULTS}I", data)):
        words, results = lanes[place], list(results)
        if words[13]:
            compared += 1
            if name.startswith("quad"):
                good = check_quad(name.removeprefix("quad_"), words, results)
            elif name.startswith("math"):
                good = check_math(name, words, results)
            elif name.startswith("sat"):
                good = check_saturated(name, words, results)
            elif name.startswith("cell"):
                good = check_cell(name, words, results)
            elif name.startswith("narrow"):
                good = check_narrow(name, words, results)
            elif name.startswith("div"):
                good = check_division(name, words, results)
            elif name.startswith(ONCE):
                good = check_once(name, words, results)
            elif name.startswith(CONVERSIONS):
                good = check_conversion(target, name, words, results)
            else:
                good = check_float(name, words, results)
        else:
            good = results == [OLD] * 4 + [1, 1]
        if not good:
            wrong.append((place, words, results))
    return {"compared": compared, "failure_count": len(wrong), "first": wrong[:3]}
