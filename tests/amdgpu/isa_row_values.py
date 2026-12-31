"""The rows of `isa_rows.py` that only use registers: 128-bit integers, `.f64`, the types of 16 bits and `.f32x2`.

Each lane has 12 operand words in `v40` to `v51`, a predicate operand, and a word that says whether it takes part.
The expected results are computed here with Python integers and fractions. A NaN result may have any bits.
"""

import struct
from fractions import Fraction

PREFIX = "value_"
WORDS, RESULTS = 14, 6
OLD = 0xDEADBEEF
MASK = 2**128 - 1

# Exponent bits, fraction bits.
FORMATS = {"f16": (5, 10), "bf16": (8, 7), "f32": (8, 23), "f64": (11, 52)}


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


def arithmetic(operation, kind, saturate, a, b, c):
    """Whether any result is right, and the value otherwise."""
    if operation == "add":
        exact = add(a, b)
    elif operation == "sub":
        exact = add(a, opposite(b))
    elif operation == "mul":
        exact = multiply(a, b)
    else:
        exact = add(multiply(a, b), c)
    # `.f32x2` uses the binary32 instructions. The other types compute in binary64.
    value = rounded("f32" if kind == "pair" else "f64", exact)
    if saturate:
        if value[0] == "nan":
            return None  # PTX leaves it open.
        zero, one = ("number", False, Fraction(0)), ("number", False, Fraction(1))
        value = max(min(value, one, key=order), zero, key=order)
    if kind in ("f16", "bf16"):
        value = rounded(kind, rounded("f32", value))
    elif kind == "f32":
        value = rounded("f32", value)
    return value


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
            if p[0] == "nan" or q[0] == "nan":
                expected = b if p[0] == "nan" else a
            else:
                other = order(q) < order(p) if operation == "min" else order(q) > order(p)  # fmt: skip
                expected = b if other else a
            if code != expected:
                return False
            continue
        value = arithmetic(
            operation, "pair" if kind == "f32x2" else base, saturate, p, q, decode(base, c)
        )  # fmt: skip
        if value is not None and not same_value(decode(base, code), value, saturate):
            return False
    return True


def joined(words):
    return sum(word << 32 * k for k, word in enumerate(words))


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
    kind = next(part for part in name.split("_") if part.removesuffix("x2") in FORMATS)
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
    for k, (low, high) in enumerate(codes):
        if base == "f64":
            words[2 * k], words[2 * k + 1] = low & 0xFFFFFFFF, low >> 32
        elif base == "f32":
            words[2 * k], words[2 * k + 1] = low, high
        else:
            words[2 * k] = low | high << 16
    return words


def run(lanes, name, execute):
    """`execute` takes the operand bytes and returns the result bytes."""
    data = execute(struct.pack(f"<{WORDS * len(lanes)}I", *(word for words in lanes for word in words)))  # fmt: skip
    compared, wrong = 0, []
    for place, results in enumerate(struct.iter_unpack(f"<{RESULTS}I", data)):
        words, results = lanes[place], list(results)
        if words[13]:
            compared += 1
            check = check_quad if name.startswith("quad") else check_float
            good = check(name.removeprefix("quad_"), words, results)
        else:
            good = results == [OLD] * 4 + [1, 1]
        if not good:
            wrong.append((place, words, results))
    return {"compared": compared, "errors": len(wrong), "first": wrong[:3]}
