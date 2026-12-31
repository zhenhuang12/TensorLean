"""Compare a GPU's FP8/BF8 conversions with the formats bound in AMDGPU/Semantics/FloatFormat.lean.

Every code is decoded. Every finite value, every midpoint between neighbours and the values
next to each midpoint are encoded, which observes round to nearest even.
"""

import argparse
import itertools
import json
import math
import struct
import subprocess
import tempfile
from datetime import datetime, timezone
from pathlib import Path

# (exponent bits, mantissa bits, bias, encoding of non-finite values), as in the Lean definitions.
FORMATS = {
    "gfx950": {"fp8": (4, 3, 7, "fn"), "bf8": (5, 2, 15, "ieee")},
    "gfx942": {"fp8": (4, 3, 8, "fnuz"), "bf8": (5, 2, 16, "fnuz")},
}


def to_bits(value):
    return struct.unpack("<I", struct.pack("<f", value))[0]


def to_float(bits):
    return struct.unpack("<f", struct.pack("<I", bits))[0]


def decode(code, form):
    ebits, mbits, bias, nonfinite = form
    sign = -1.0 if code >> 7 else 1.0
    exponent = (code >> mbits) & ((1 << ebits) - 1)
    mantissa = code & ((1 << mbits) - 1)
    top = exponent == (1 << ebits) - 1
    if nonfinite == "fnuz" and code == 0x80:
        return math.nan
    if nonfinite == "fn" and top and mantissa == (1 << mbits) - 1:
        return math.nan
    if nonfinite == "ieee" and top:
        return math.nan if mantissa else sign * math.inf
    if exponent == 0:
        return sign * math.ldexp(mantissa, 1 - bias - mbits)
    return sign * math.ldexp(mantissa + (1 << mbits), exponent - bias - mbits)


def encode_cases(form):
    """Map float32 inputs to the code round to nearest even must return."""
    codes = [c for c in range(128) if math.isfinite(decode(c, form))]
    cases = {}
    for low, high in itertools.pairwise(codes):
        middle = (decode(low, form) + decode(high, form)) / 2
        bits = to_bits(middle)
        assert to_float(bits) == middle
        cases[to_bits(decode(low, form))] = low
        cases[bits - 1] = low
        cases[bits] = low if low % 2 == 0 else high
        cases[bits + 1] = high
    cases[to_bits(decode(codes[-1], form))] = codes[-1]
    negative_zero = 0 if form[3] == "fnuz" else 0x80
    for bits, code in list(cases.items()):
        cases[bits | 0x80000000] = code | 0x80 if code else negative_zero
    return cases


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", choices=FORMATS, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    formats = FORMATS[args.target]
    cases = {name: encode_cases(form) for name, form in formats.items()}
    inputs = sorted({*range(256), *cases["fp8"], *cases["bf8"]})
    source = Path(__file__).with_name("fp8_probe.hip")
    with tempfile.TemporaryDirectory(dir="/tmp") as temp:
        program = Path(temp) / "probe"
        subprocess.run(
            ["hipcc", f"--offload-arch={args.target}", source, "-o", program],
            check=True,
        )
        lines = subprocess.run(
            [program],
            input="\n".join(f"{bits:x}" for bits in inputs),
            text=True,
            capture_output=True,
            check=True,
        ).stdout.splitlines()
    device, *rows = lines
    if device.split(":")[0] != args.target or len(rows) != len(inputs):
        raise SystemExit(f"unexpected device or output size: {device}, {len(rows)}")
    failures = []
    for row in rows:
        bits, fp8, bf8, to_fp8, to_bf8 = (int(word, 16) for word in row.split())
        for name, wide, narrow in (("fp8", fp8, to_fp8), ("bf8", bf8, to_bf8)):
            if bits < 256:
                expected = decode(bits, formats[name])
                same = (
                    math.isnan(to_float(wide))
                    if math.isnan(expected)
                    else wide == to_bits(expected)
                )
                if not same:
                    failures.append(
                        f"decode {name} {bits:#x}: {wide:#x}, not {expected}"
                    )
            if bits in cases[name] and narrow != cases[name][bits]:
                failures.append(
                    f"encode {name} {bits:#x}: {narrow:#x}, not {cases[name][bits]:#x}"
                )
    report = {
        "utc": datetime.now(timezone.utc).isoformat(),
        "target": args.target,
        "target_id": device,
        "decoded_codes": 256,
        "encoded_values": {name: len(items) for name, items in cases.items()},
        "failures": failures,
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report, indent=2))
    raise SystemExit(bool(failures))


if __name__ == "__main__":
    main()
