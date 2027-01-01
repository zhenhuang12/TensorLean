"""Capture official AMD kernels that are launched outside Triton.

These are the assembly attention kernels and the HIP kernels of AITER, and the
Composable Kernel (CK) backend of FlashAttention. Each case runs in its own
process, so that the HIP runtime writes its code objects and its launch log to a
fresh directory. The kernels and their hosts stay unmodified.

Some cases run only when named with --case:
- Those that enter through flash_attn need the CK build of the pinned
  FlashAttention in the environment.
- Those in REVISIONS need an AITER checkout at that newer revision.
- Those that enter through CK's own example need its path in CK_EXAMPLE, and the
  clean CK checkout it was built from in CK_SOURCE.

    capture_native.py --target gfx950 --output DIR [--case NAME ...]
    capture_native.py --check DIR
"""

import argparse
import hashlib
import importlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from datetime import datetime, timezone
from pathlib import Path

import capture_paths
from capture import (
    check_elf,
    embedded_metadata,
    instruction_inventory,
    kernel_symbols,
    note_text,
    sha256,
)
from capture_paths import BOTH, LINT, SEED, compare, random_bf16

FORWARD = ["aiter::fmha_fwd_hd128_bf16"]
BACKWARD = [
    *FORWARD,
    "aiter::fmha_bwd_hd128_odo_bf16",
    "aiter::fmha_bwd_hd128_bf16",
    "aiter::fmha_bwd_hd128_dq_",
]


FLASH_ATTENTION = "928cdea0aaa96ea99a366109cc64d4207a69b84d"
CK_REVISION = "6ea412f8eb7ee27cc0c976d6952a6d4d3e725901"
CK_EXAMPLE = "tile_example_fmha_fwd"
AITER_WITH_ACCUMULATION = "bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df"


# Cases. Each function returns {output: (observed, expected, relative bound)}.


def dense_attention(rows, columns, causal=False, backward=True):
    import torch

    q, dout = [random_bf16(2, rows, 2, 128) for _ in range(2)]
    k, v = [random_bf16(2, columns, 2, 128) for _ in range(2)]
    inputs = [x.requires_grad_(backward) for x in (q, k, v)]
    out, lse, *_ = importlib.import_module("aiter.ops.mha").flash_attn_func(
        *inputs, causal=causal, deterministic=False, return_lse=True
    )
    if backward:
        out.backward(dout)
    mask = capture_paths.attention_mask(rows, columns, causal)
    expected = [
        torch.stack(p)
        for p in zip(
            *(
                capture_paths.attention_reference(
                    q[b], k[b], v[b], mask, 128**-0.5, dout[b]
                )
                for b in range(2)
            )
        )
    ]
    return attention_results(out, lse, inputs, expected, backward)


def varlen_attention():
    lengths_q, lengths_k = [1, 130, 64], [77, 256, 3]
    offsets, ranges = capture_paths.split_sequences(lengths_q, lengths_k)
    q, dout = [random_bf16(sum(lengths_q), 2, 128) for _ in range(2)]
    k, v = [random_bf16(sum(lengths_k), 2, 128) for _ in range(2)]
    inputs = [x.requires_grad_() for x in (q, k, v)]
    out, lse, *_ = importlib.import_module("aiter.ops.mha").flash_attn_varlen_func(
        *(*inputs, *offsets, max(lengths_q), max(lengths_k)),
        deterministic=False,
        return_lse=True,
    )
    out.backward(dout)
    expected = capture_paths.stack_reference(
        capture_paths.attention_reference(
            *(q[a], k[b], v[b]),
            capture_paths.attention_mask(a.stop - a.start, b.stop - b.start),
            128**-0.5,
            dout[a],
        )
        for a, b in ranges
    )
    return attention_results(out, lse, inputs, expected, True)


def attention_results(out, lse, inputs, expected, backward):
    results = capture_paths.forward_results(out, lse, expected)
    if backward:
        for name, x, reference in zip(("dQ", "dK", "dV"), inputs, expected[2:]):
            results[name] = (x.grad, reference, 2e-2)
    return results


def hyper_connection_norm():
    """D[s] = X[s] W[s]^T and the squared row norms of X[s], for four K splits.

    The kernel stores whole tiles, so columns past the last one are written too.
    Like aiter.ops.mhc.mhc_pre, pass a slice of a buffer padded to 32 columns.
    """
    import torch

    rows, columns, dim, splits = 96, 24, 1024, 4
    x, w = random_bf16(rows, dim), torch.randn(columns, dim, device="cuda")
    padded = torch.empty(splits, rows, (columns + 31) // 32 * 32, device="cuda")
    out = padded[:, :, :columns]
    norms = torch.empty(splits, rows, device="cuda")
    importlib.import_module("aiter.ops.mhc").mhc_pre_gemm_sqrsum(out, norms, x, w)
    x_parts = x.double().view(rows, splits, -1)
    w_parts = w.double().view(columns, splits, -1)
    return {
        "D": (out, torch.einsum("msk,nsk->smn", x_parts, w_parts), 1e-5),
        "sqr_sum": (norms, x_parts.square().sum(-1).T, 1e-5),
    }


def ck_kv_cache(**options):
    """Decode through FlashAttention, where the caller chooses the split count."""
    function = importlib.import_module("flash_attn").flash_attn_with_kvcache
    results, _ = capture_paths.kv_cache(None, function=function, **options)
    return results


def ck_deterministic_batch_backward(head_size):
    """The deterministic backward for one length. Its accumulator has several splits."""
    import torch

    rows, columns = 201, 330
    q, dout = [random_bf16(3, rows, 2, head_size) for _ in range(2)]
    k, v = [random_bf16(3, columns, 2, head_size) for _ in range(2)]
    inputs = [x.requires_grad_() for x in (q, k, v)]
    out = importlib.import_module("flash_attn").flash_attn_func(
        *inputs, deterministic=True
    )
    out.backward(dout)
    mask = capture_paths.attention_mask(rows, columns)
    batches = [
        capture_paths.attention_reference(
            q[b], k[b], v[b], mask, head_size**-0.5, dout[b]
        )
        for b in range(3)
    ]
    expected = [torch.stack(parts) for parts in zip(*batches)]
    results = {"O": (out, expected[0], 1e-2)}
    for name, x, reference in zip(("dQ", "dK", "dV"), inputs, expected[2:]):
        results[name] = (x.grad, reference, 2e-2)
    return results


def ck_deterministic_backward(head_size=128):
    """The deterministic varlen backward clears its accumulator on the device."""

    lengths_q, lengths_k = [1, 130, 64], [77, 256, 3]
    offsets, ranges = capture_paths.split_sequences(lengths_q, lengths_k)
    q, dout = [random_bf16(sum(lengths_q), 2, head_size) for _ in range(2)]
    k, v = [random_bf16(sum(lengths_k), 2, head_size) for _ in range(2)]
    inputs = [x.requires_grad_() for x in (q, k, v)]
    out = importlib.import_module("flash_attn").flash_attn_varlen_func(
        *(*inputs, *offsets, max(lengths_q), max(lengths_k)), deterministic=True
    )
    out.backward(dout)
    expected = capture_paths.stack_reference(
        capture_paths.attention_reference(
            *(q[a], k[b], v[b]),
            capture_paths.attention_mask(a.stop - a.start, b.stop - b.start),
            head_size**-0.5,
            dout[a],
        )
        for a, b in ranges
    )
    results = {"O": (out, expected[0], 1e-2)}
    for name, x, reference in zip(("dQ", "dK", "dV"), inputs, expected[2:]):
        results[name] = (x.grad, reference, 2e-2)
    return results


def masked_grouped_gemm(fp8=False):
    """Each group multiplies its leading rows. The weights are preshuffled."""
    import torch

    counts, rows, columns, dim = [70, 0, 129, 256], 256, 512, 1024
    groups = len(counts)
    x, w = random_bf16(groups, rows, dim), random_bf16(groups, columns, dim)
    real_x, real_w, scales = x.double(), w.double(), []
    if fp8:
        dtype = capture_paths.native_fp8()
        x, x_scale = capture_paths.fp8_codes(x, dtype)
        w, w_scale = capture_paths.fp8_codes(w, dtype)
        scales = [
            x_scale * (1 + torch.rand(groups, rows, 1, device="cuda")),
            w_scale * (1 + torch.rand(groups, columns, 1, device="cuda")),
        ]
        real_x, real_w = [
            a.double() * s.double() for a, s in zip((x, w), scales, strict=True)
        ]
    y = torch.zeros(groups, rows, columns, device="cuda", dtype=torch.bfloat16)
    shuffled = importlib.import_module("aiter.ops.shuffle").shuffle_weight(
        w, layout=(16, 16)
    )
    importlib.import_module("aiter.ops.deepgemm").deepgemm(
        x, shuffled, y, torch.tensor(counts, device="cuda", dtype=torch.int32), *scales
    )
    expected = torch.einsum("gmk,gnk->gmn", real_x, real_w)
    inside = torch.arange(rows)[None] < torch.tensor(counts)[:, None]
    return {
        "Y": (y.cpu()[inside], expected.cpu()[inside], 1e-2),
        "Y outside the groups": (y.cpu()[~inside], None, None),
    }


def native_split_kv(num_splits):
    """The hand-written D64 split-KV forward. The caller chooses the split count."""
    import torch

    rows, columns = 100, 16384
    q = random_bf16(2, rows, 2, 64)
    k, v = [random_bf16(2, columns, 2, 64) for _ in range(2)]
    out, lse, *_ = importlib.import_module("aiter.ops.mha").flash_attn_func(
        q, k, v, num_splits=num_splits, return_lse=True
    )
    mask = capture_paths.attention_mask(rows, columns)
    expected = [
        capture_paths.attention_reference(q[b], k[b], v[b], mask, 64**-0.5)
        for b in range(2)
    ]
    return capture_paths.forward_results(
        out, lse, [torch.stack(p) for p in zip(*expected)]
    )


def ck_paged_varlen(lengths_q, lengths_k):
    """Paged varlen forward of AITER. It derives the split count from the shapes."""
    import torch

    heads, dim, page = 1, 128, 128
    pages = [(n + page - 1) // page for n in lengths_k]
    q = random_bf16(sum(lengths_q), heads, dim)
    k, v = [random_bf16(sum(pages), page, heads, dim) for _ in range(2)]
    # Physical pages in shuffled order, so the table has to be read.
    order = torch.randperm(sum(pages)).to(torch.int32)
    table = torch.zeros(len(pages), max(pages), dtype=torch.int32)
    for row, part in zip(table, order.split(pages)):
        row[: len(part)] = part
    offsets, ranges = capture_paths.split_sequences(lengths_q, lengths_k)
    out, lse, *_ = importlib.import_module("aiter.ops.mha").mha_varlen_fwd(
        *(q, k, v, *offsets, max(lengths_q), max(lengths_k), min(lengths_q)),
        *(0.0, dim**-0.5, 0.0, False, False, -1, -1, 0, True, False),
        block_table=table.cuda(),
    )
    expected = []
    for part, length, (rows, _) in zip(order.split(pages), lengths_k, ranges):
        keys, values = [
            x[part.long().cuda()].flatten(0, 1)[:length].contiguous() for x in (k, v)
        ]
        mask = capture_paths.attention_mask(rows.stop - rows.start, length)
        expected.append(
            capture_paths.attention_reference(q[rows], keys, values, mask, dim**-0.5)
        )
    return capture_paths.forward_results(
        out, lse, capture_paths.stack_reference(expected)
    )


def accumulated_fp8_gemm(groups):
    """D[g] += A[g]^T B[g] with one E8M0 scale per 128 elements along K."""
    import torch

    rows, columns, dim = 200, 300, 1024
    codes, scales, reals = [], [], []
    for width in (rows, columns):
        x = (8 * torch.randn(groups * dim, width, device="cuda")).to(
            torch.float8_e4m3fn
        )
        exponents = torch.randint(110, 122, (groups * dim // 128, width)).cuda()
        real = x.double() * torch.exp2(exponents.double() - 127).repeat_interleave(
            128, 0
        )
        codes.append(x)
        scales.append(exponents.to(torch.uint8))
        reals.append(real.view(groups, dim, width))
    d = 32 * torch.randn(groups, rows, columns, device="cuda")
    expected = d.double() + reals[0].transpose(1, 2) @ reals[1]
    layout = torch.full((groups,), dim, dtype=torch.int32, device="cuda")
    module = importlib.import_module("aiter.ops.opus.gemm_op_a8w8_blockscale_grouped")
    module.k_grouped_fp8_blockscale_gemm_tn_contiguous(
        *(codes[0], scales[0], codes[1], scales[1], d, layout),
        c=d,
        backend=module.PATH_OPUS,
    )
    return {"D": (d, expected, 1e-5)}


CK_DECODE = ["ck_tile::FmhaFwdSplitKVKernel<", "ck_tile::FmhaFwdSplitKVCombineKernel<"]
CK_ENTRY = "flash_attn.flash_attn_with_kvcache"
ACCUMULATED_FP8 = [
    "opus_gemm_gfx950_mxfp8_k_grouped_",
    "opus_gemm_gfx950_mxfp8_k_grouped_",
]
# name: (function, options, part of each expected kernel name, entry point)
CASES = {
    "asm-bwd": (
        dense_attention,
        {"rows": 256, "columns": 256},
        BACKWARD,
        "aiter.ops.mha.flash_attn_func",
    ),
    "asm-bwd-unequal": (
        dense_attention,
        {"rows": 201, "columns": 330},
        BACKWARD,
        "aiter.ops.mha.flash_attn_func",
    ),
    "asm-bwd-causal": (
        dense_attention,
        {"rows": 256, "columns": 256, "causal": True},
        BACKWARD,
        "aiter.ops.mha.flash_attn_func",
    ),
    "asm-varlen-bwd": (
        varlen_attention,
        {},
        BACKWARD,
        "aiter.ops.mha.flash_attn_varlen_func",
    ),
    "asm-fwd-causal-masked-rows": (
        dense_attention,
        {"rows": 330, "columns": 201, "causal": True, "backward": False},
        FORWARD,
        "aiter.ops.mha.flash_attn_func",
    ),
    "mhc-pre-gemm": (
        hyper_connection_norm,
        {},
        ["void aiter::mhc_pre_gemm_sqrsum_kernel<"],
        "aiter.ops.mhc.mhc_pre_gemm_sqrsum",
    ),
    "ck-deepgemm-bf16": (
        masked_grouped_gemm,
        {},
        ["GroupedFlatmmKernel"],
        "aiter.ops.deepgemm.deepgemm",
    ),
    "ck-deepgemm-fp8": (
        masked_grouped_gemm,
        {"fp8": True},
        ["GroupedFlatmmKernel"],
        "aiter.ops.deepgemm.deepgemm",
    ),
    "ck-varlen-bwd-deterministic": (
        ck_deterministic_backward,
        {},
        [
            "ck_tile::FmhaFwdKernel<",
            "ck_tile::FmhaBwdPrepareWorkspaceKernel<",
            "ck_tile::FmhaBwdOGradDotOKernel<",
            "::DqAccPrezeroKernel",
            "ck_tile::FmhaBwdDQDKDVKernel<",
            "ck_tile::FmhaBwdConvertQGradKernel<",
        ],
        "flash_attn.flash_attn_varlen_func",
    ),
    "ck-varlen-bwd-deterministic-head-104": (
        ck_deterministic_backward,
        {"head_size": 104},
        [
            "ck_tile::FmhaFwdKernel<",
            "ck_tile::FmhaBwdPrepareWorkspaceKernel<",
            "ck_tile::FmhaBwdOGradDotOKernel<",
            "::DqAccPrezeroKernel",
            "ck_tile::FmhaBwdDQDKDVKernel<",
            "ck_tile::FmhaBwdConvertQGradKernel<",
        ],
        "flash_attn.flash_attn_varlen_func",
    ),
    "ck-bwd-deterministic": (
        ck_deterministic_batch_backward,
        {"head_size": 128},
        [
            "ck_tile::FmhaFwdKernel<",
            "ck_tile::FmhaBwdPrepareWorkspaceKernel<",
            "ck_tile::FmhaBwdOGradDotOKernel<",
            "ck_tile::FmhaBwdDQDKDVKernel<",
            "ck_tile::FmhaBwdConvertQGradKernel<",
        ],
        "flash_attn.flash_attn_func",
    ),
    "ck-bwd-deterministic-head-104": (
        ck_deterministic_batch_backward,
        {"head_size": 104},
        [
            "ck_tile::FmhaFwdKernel<",
            "ck_tile::FmhaBwdPrepareWorkspaceKernel<",
            "ck_tile::FmhaBwdOGradDotOKernel<",
            "ck_tile::FmhaBwdDQDKDVKernel<",
            "ck_tile::FmhaBwdConvertQGradKernel<",
        ],
        "flash_attn.flash_attn_func",
    ),
    "ck-splitkv": (
        ck_kv_cache,
        {"batch": 2, "columns": 1024, "num_splits": 4},
        CK_DECODE,
        CK_ENTRY,
    ),
    "ck-splitkv-one-split": (
        ck_kv_cache,
        {"batch": 2, "columns": 1024, "num_splits": 1},
        CK_DECODE,
        CK_ENTRY,
    ),
    "ck-splitkv-empty-keys": (
        ck_kv_cache,
        {"batch": 2, "columns": 1024, "num_splits": 8, "used": [1000, 0]},
        CK_DECODE,
        CK_ENTRY,
    ),
    "ck-splitkv-append": (
        ck_kv_cache,
        {"batch": 2, "columns": 1024, "append": 3, "num_splits": 8},
        ["ck_tile::FmhaFwdAppendKVKernel<", *CK_DECODE],
        CK_ENTRY,
    ),
    "ck-paged-varlen-many-splits": (
        ck_paged_varlen,
        {"lengths_q": [40], "lengths_k": [16300]},
        CK_DECODE,
        "aiter.ops.mha.mha_varlen_fwd",
    ),
    "ck-paged-varlen": (
        ck_paged_varlen,
        {"lengths_q": [40, 130, 1], "lengths_k": [5000, 16384, 77]},
        CK_DECODE,
        "aiter.ops.mha.mha_varlen_fwd",
    ),
    "opus-gemm-fp8-accumulate": (
        accumulated_fp8_gemm,
        {"groups": 1},
        ACCUMULATED_FP8,
        "aiter.ops.opus.k_grouped_fp8_blockscale_gemm_tn_contiguous",
    ),
    "opus-bmm-fp8-accumulate": (
        accumulated_fp8_gemm,
        {"groups": 4},
        ACCUMULATED_FP8,
        "aiter.ops.opus.k_grouped_fp8_blockscale_gemm_tn_contiguous",
    ),
    **{
        f"native-splitkv-{n}": (
            native_split_kv,
            {"num_splits": n},
            ["fmha_fwd_d64_bf16_msk0_split(", "fmha_fwd_d64_bf16_combine("],
            "aiter.ops.mha.flash_attn_func",
        )
        for n in (16, 128, 256)
    },
    # The CK example validates its result against its own CPU reference.
    **{
        f"ck-example-splitkv-{n}": (
            None,
            {"num_splits": n, "s": 200, "s_k": 16384},
            CK_DECODE,
            CK_EXAMPLE,
        )
        for n in (16, 32, 64, 128)
    },
}

# Cases that exist on one target only, and cases that need a newer AITER.
SINGLE_TARGET = {
    "native-splitkv-16": "gfx942",
    "native-splitkv-128": "gfx942",
    "native-splitkv-256": "gfx942",
    "opus-gemm-fp8-accumulate": "gfx950",
    "opus-bmm-fp8-accumulate": "gfx950",
}
REVISIONS = {
    "ck-paged-varlen-many-splits": AITER_WITH_ACCUMULATION,
    "ck-paged-varlen": AITER_WITH_ACCUMULATION,
    "opus-gemm-fp8-accumulate": AITER_WITH_ACCUMULATION,
    "opus-bmm-fp8-accumulate": AITER_WITH_ACCUMULATION,
}


def default_cases(target):
    """The cases that the pinned AITER of the target runs without further setup."""
    return [
        name
        for name, (*_, entry) in CASES.items()
        if entry.startswith("aiter.")
        and name not in REVISIONS
        and SINGLE_TARGET.get(name, target) == target
    ]


# Launch log of the HIP runtime.


def is_official(name):
    # CK kernel names start with a templated return type. The demangler of the
    # runtime leaves names with an FP8 template argument mangled.
    return (
        "aiter::" in name
        or "ck_tile::" in name
        or name.startswith(("_ZN7ck_tile", "opus_gemm_", "fmha_fwd_d64_bf16_"))
    )


def dispatch_matches(names, expected):
    return len(names) == len(expected) and all(
        part in name for name, part in zip(names, expected)
    )


def parse_launches(log):
    """AITER and CK launches with their sizes and arguments, in order.

    AMD_LOG_LEVEL=4 prints the launch call, one line per argument, then the
    kernel name. Launches by PyTorch or the runtime itself are left out.
    """
    launches, call, arguments = [], None, []
    for line in log.splitlines():
        if match := re.search(r" (hip\w*LaunchKernel) \( (.*) \)", line):
            call, arguments = (match[1], match[2]), []
        elif match := re.search(r"\] Arg(\d+): +(.*?) ?= (ptr|val):(\S+)(.*)", line):
            if int(match[1]) != len(arguments):
                arguments = []
            size = re.search(r"size:0x([0-9a-f]+)", match[5])
            value = match[4]
            if match[3] == "ptr":
                # Addresses change between runs. Keep only their alignment.
                value = None if value == "(nil)" else int(value, 16) % 256
            arguments.append(
                {
                    "name": match[2].strip(),
                    "kind": match[3],
                    "value": value,
                    "size": int(size[1], 16) if size else 8,
                }
            )
        elif match := re.search(r"ShaderName : (.*?)\s*$", line):
            if is_official(match[1]):
                if call is None:
                    raise ValueError(f"no launch call for {match[1]}")
                launches.append(
                    {
                        "name": match[1],
                        "api": call[0],
                        "sizes": launch_sizes(*call),
                        "arguments": arguments,
                    }
                )
            call, arguments = None, []
    return launches


def launch_sizes(api, text):
    """Global size and workgroup size, both in the units of the called API."""
    if groups := re.findall(r"\{(\d+),(\d+),(\d+)\}", text):
        numbers = [int(n) for group in groups for n in group]
    else:
        numbers = [int(n) for n in text.split(", ")[1:7]]
    if len(numbers) != 6:
        raise ValueError(f"unknown {api} arguments: {text}")
    return {"grid": numbers[:3], "workgroup": numbers[3:]}


# Code objects.


def llvm(tool, *arguments, **options):
    path = Path(os.getenv("ROCM_PATH", "/opt/rocm")) / "llvm/bin" / tool
    program = path if path.is_file() else shutil.which(tool)
    if not program:
        raise ValueError(f"{tool} is required")
    return subprocess.run(
        [program, *arguments], capture_output=True, check=True, text=True, **options
    ).stdout


def object_symbols(path):
    """{demangled name: symbol} of the kernels in one code object.

    The demanglers of LLVM and binutils place parentheses differently, and the
    HIP runtime agrees with one or the other. Both spellings are listed, and the
    symbol itself for names the runtime cannot demangle.
    """
    table = llvm("llvm-readelf", "--dyn-symbols", "-W", path)
    symbols = re.findall(r"\s(\S+)\.kd$", table, re.MULTILINE)
    text = "\n".join(symbols)
    spellings = [llvm("llvm-cxxfilt", input=text)]
    if binutils := shutil.which("c++filt"):
        spellings.append(
            subprocess.run(
                [binutils], input=text, capture_output=True, check=True, text=True
            ).stdout
        )
    return {symbol: symbol for symbol in symbols} | {
        name: symbol
        for names in spellings
        for name, symbol in zip(names.splitlines(), symbols, strict=True)
    }


def without_addresses(text):
    """Clear the distance in s_getpc_b64 followed by s_add_u32 with a literal.

    It is the only part of the code that depends on the position in the object.
    """
    words = [int.from_bytes(text[i : i + 4], "little") for i in range(0, len(text), 4)]
    for i in range(len(words) - 2):
        reads_pc = words[i] & 0xFF80FFFF == 0xBE801C00
        if reads_pc and words[i + 1] & 0xFF80FF00 == 0x8000FF00:
            words[i + 2] = 0
    return words


def kernel_payload(path, symbol):
    """Code and descriptor of a kernel, independent of their addresses."""
    (_, text), (_, descriptor) = kernel_symbols(path.read_bytes(), symbol, unsized=True)
    return without_addresses(text), descriptor[:16] + descriptor[24:]


def find_objects(names, dump):
    """{name: (code object, symbol, other code objects with the same kernel)}.

    A kernel template used in two source files is compiled into two code objects.
    The log does not tell which one runs, so both must hold the same kernel.
    """
    found = {}
    for path in sorted(dump.glob("_code_object*.o")):
        for name, symbol in object_symbols(path).items():
            if name not in names:
                continue
            if name not in found:
                found[name] = (path, symbol, [])
                continue
            first, _, others = found[name]
            if sha256(first) == sha256(path):
                continue
            if kernel_payload(first, symbol) != kernel_payload(path, symbol):
                raise ValueError(f"two code objects hold different code for {name}")
            others.append(sha256(path))
    if missing := set(names) - set(found):
        raise ValueError(f"no code object for {sorted(missing)}")
    return found


def save_object(path, symbol, target, output):
    flags = check_elf(path.read_bytes(), target)
    digest = sha256(path)
    folder = output / digest
    folder.mkdir(exist_ok=True)
    stored = folder / "kernel.hsaco"
    if not stored.exists():
        shutil.copyfile(path, stored)
        notes = llvm(
            "llvm-readobj", "--file-headers", "--notes", "--symbols", str(stored)
        )
        (folder / "metadata.txt").write_text(notes)
        (folder / "disassembly.txt").write_text(
            llvm("llvm-objdump", "-d", f"--mcpu={target}", str(stored))
        )
    return {"symbol": symbol, "code_object_sha256": digest, "elf_flags": flags}


def kernel_entry(metadata, symbol):
    """The metadata lines of one kernel. A code object may hold many."""
    kernels = metadata.split("amdhsa.kernels:", 1)[1]
    entries = re.split(r"^  - ", kernels, flags=re.MULTILINE)
    named = [
        entry
        for entry in entries
        if re.search(
            rf"^\s*\.symbol:\s+'?{re.escape(symbol)}\.kd'?\s*$", entry, re.MULTILINE
        )
    ]
    if len(named) != 1:
        raise ValueError(f"expected one metadata entry for {symbol}")
    return named[0]


def inspect_object(folder, launch, target, isa):
    """Tie the stored text files and the launch to the ELF payload."""
    symbol = launch["symbol"]
    binary = (folder / "kernel.hsaco").read_bytes()
    if hashlib.sha256(binary).hexdigest() != launch["code_object_sha256"]:
        raise ValueError("HSACO digest mismatch")
    if check_elf(binary, target) != launch["elf_flags"]:
        raise ValueError("ELF flags mismatch")
    (pc, text), (descriptor_pc, descriptor) = kernel_symbols(
        binary, symbol, unsized=True
    )
    kernarg = int.from_bytes(descriptor[8:12], "little")
    offset = int.from_bytes(descriptor[16:24], "little", signed=True)
    if len(descriptor) != 64 or descriptor_pc + offset != pc:
        raise ValueError("descriptor entry point mismatch")
    metadata = note_text((folder / "metadata.txt").read_text())
    if metadata != embedded_metadata(binary):
        raise ValueError("metadata differs from the embedded HSACO note")
    entry = kernel_entry(metadata, symbol)
    fields = {
        field: int(value)
        for field, value in re.findall(r"^\s*(\.\w+):\s+(\d+)\s*$", entry, re.MULTILINE)
    }
    if fields[".wavefront_size"] != 64:
        raise ValueError("expected a wave64 kernel")
    # Assembly kernels leave the size in the descriptor at 0, meaning unknown.
    size = fields[".kernarg_segment_size"]
    if kernarg not in {0, size}:
        raise ValueError("kernarg size of descriptor and metadata differ")
    if sum(argument["size"] for argument in launch["arguments"]) > size:
        raise ValueError("launch arguments exceed the kernarg segment")
    disassembly = (folder / "disassembly.txt").read_text()
    if f"<{symbol}>:" not in disassembly:
        raise ValueError(f"incomplete disassembly for {symbol}")
    return {
        "entry_pc": pc,
        "code_bytes": len(text),
        "kernarg_bytes": size,
        "instructions": instruction_inventory(disassembly, symbol, pc, text, isa),
    }


# Capture.


def checkout_record(package, ck_path, revision):
    """Host code, HIP sources and assembly objects must equal the revision."""
    root = Path(importlib.import_module(package).__file__).resolve().parents[1]

    def git(folder, *arguments):
        return subprocess.check_output(
            ["git", "-C", str(folder), *arguments], text=True
        ).strip()

    if git(root, "rev-parse", "HEAD") != revision:
        raise ValueError(f"unexpected {package} checkout")
    ck = root / ck_path
    changes = git(
        root, "status", "--porcelain", "-uno", "--", ".", f":!{ck.relative_to(root)}"
    )
    if changes:
        raise ValueError(f"modified {package} checkout: {changes}")
    return {
        "composable_kernel_revision": git(ck, "rev-parse", "HEAD"),
        "composable_kernel_changes": git(ck, "status", "--porcelain", "-uno"),
        "object_folders": [
            str(root / "hsa"),
            str(root / "csrc/opus_gemm/gen_co"),
        ],
    }


def mark_log():
    """Leave a line in the launch log. Nothing else in a case asks for this."""
    import torch

    torch.cuda.synchronize()
    torch.cuda.mem_get_info()


def recorded_log(log):
    """The part between the two marks. The runtime writes it out at exit."""
    parts = re.split(r"^.* hipMemGetInfo \(.*$", log, flags=re.MULTILINE)
    if len(parts) != 3:
        raise ValueError(
            f"expected two marks in the launch log, found {len(parts) - 1}"
        )
    return parts[1]


def run_case(name, target, result_path):
    """Call the entry point. Runs in a child process that logs and dumps."""
    import torch

    function, options, _, entry = CASES[name]
    _, environment = capture_paths.environment_record(target)
    if environment["revision"] != REVISIONS.get(name, environment["revision"]):
        raise ValueError(f"{name} needs AITER {REVISIONS[name]}")
    environment.pop("triton")
    if entry.startswith("flash_attn."):
        for field in ("source_sha256", "source_trees"):
            environment.pop(field)
        environment["repository"] = "Dao-AILab/flash-attention"
        environment["revision"] = FLASH_ATTENTION
        environment["revision_method"] = "git-head"
        environment["verified_revision"] = FLASH_ATTENTION
        checkout = checkout_record(
            "flash_attn", "csrc/composable_kernel", FLASH_ATTENTION
        )
        extension = importlib.import_module("flash_attn_2_cuda").__file__
        checkout["extension_sha256"] = sha256(Path(extension))
    else:
        checkout = checkout_record(
            "aiter", "3rdparty/composable_kernel", environment["revision"]
        )

    def invoke():
        torch.manual_seed(SEED)
        return function(**options)

    # The first call builds and loads the module.
    invoke()
    mark_log()
    results = invoke()
    mark_log()

    comparison = {}
    failed = False
    for label, (observed, reference, bound) in results.items():
        if reference is None:
            values = sorted(set(map(str, observed.flatten().tolist())))
            comparison[label] = {"observed_values": values}
            continue
        try:
            comparison[label] = compare(observed, reference, bound)
        except ValueError as error:
            comparison[label] = {"error": str(error)}
            failed = True
        comparison[label]["output_sha256"] = capture_paths.tensor_sha256(observed)
    manifest = {
        **environment,
        **checkout,
        "backend": "CK" if entry.startswith("flash_attn.") else "assembly or HIP",
        "utc": datetime.now(timezone.utc).isoformat(),
        "case": name,
        "entry": entry,
        "options": options,
        "seed": SEED,
        "reference": "float64 PyTorch on CPU or GPU, independent of AITER",
        "comparison": comparison,
        "status": "failed" if failed else "passed",
    }
    result_path.write_text(json.dumps(manifest))


def example_command(binary, options):
    """The CK example in batch mode, with validation and a single launch."""
    arguments = {
        "v": 1,
        "prec": "bf16",
        "mode": 0,
        "b": 2,
        "h": 2,
        "d": 128,
        "lse": 1,
        "init": "uf",
        "seed": SEED,
        "kname": 1,
        "warmup": 0,
        "repeat": 1,
        **options,
    }
    return [binary, *(f"-{key}={value}" for key, value in arguments.items())]


def example_result(name, target, text):
    """What CK's own validation printed, with the origin of the binary."""
    agents = subprocess.check_output(["rocminfo"], text=True)
    device = re.search(rf"amdgcn-amd-amdhsa--({target}\S*)", agents)
    if not device:
        raise ValueError(f"no {target} device")
    source = Path(os.environ["CK_SOURCE"])
    git = ["git", "-C", str(source)]
    revision = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
    changes = subprocess.check_output([*git, "status", "--porcelain", "-uno"])
    if revision != CK_REVISION or changes:
        raise ValueError(f"unexpected CK checkout {revision}")
    passed = "valid:y" in text
    return {
        "target": target,
        "target_id": device[1],
        "repository": "ROCm/composable_kernel",
        "revision": revision,
        "revision_method": "git-head",
        "binary_sha256": sha256(Path(os.environ["CK_EXAMPLE"])),
        "backend": "CK",
        "utc": datetime.now(timezone.utc).isoformat(),
        "case": name,
        "entry": CK_EXAMPLE,
        "options": CASES[name][1],
        "seed": SEED,
        "reference": "CPU reference of the CK example, O within 1e-2, LSE within 1e-4",
        "comparison": {"CK validation": {"observed_values": [text.strip()]}},
        "status": "passed" if passed else "failed",
    }


def launch_log(dump):
    """The log of the process that launched the case."""
    # Compiler processes started by the build may leave logs of their own.
    logs = [p.read_text(errors="replace") for p in dump.glob("hip.log*")]
    marked = [log for log in logs if "hipMemGetInfo" in log]
    if len(marked) != 1:
        raise ValueError(f"expected one marked launch log, found {len(marked)}")
    return recorded_log(marked[0])


def capture_case(name, target, output):
    """Run one case with the HIP dump and log on, then store what it launched."""
    with tempfile.TemporaryDirectory(prefix="capture-native-") as folder:
        dump = Path(folder)
        result_path = dump / "result.json"
        environment = os.environ | {
            "GPU_DUMP_CODE_OBJECT": "1",
            "AMD_LOG_LEVEL": "4",
            "AMD_LOG_LEVEL_FILE": str(dump / "hip.log"),
        }
        if CASES[name][3] == CK_EXAMPLE:
            command = example_command(os.environ["CK_EXAMPLE"], CASES[name][1])
            run = subprocess.run(
                command,
                cwd=dump,
                env=environment,
                capture_output=True,
                check=False,
                text=True,
            )
            manifest = example_result(name, target, run.stdout + run.stderr)
            log = "".join(p.read_text(errors="replace") for p in dump.glob("hip.log*"))
        else:
            command = [sys.executable, str(Path(__file__).resolve()), "--run", name]
            command += ["--target", target, "--output", str(result_path)]
            subprocess.run(command, cwd=dump, env=environment, check=True)
            manifest = json.loads(result_path.read_text())
            log = launch_log(dump)
        launches = parse_launches(log)
        names = [launch["name"] for launch in launches]
        if not dispatch_matches(names, CASES[name][2]):
            raise ValueError(f"unexpected dispatch: {names}")

        output.mkdir(parents=True)
        objects = find_objects(names, dump)
        committed = {
            sha256(p): str(p.relative_to(folder))
            for folder in map(Path, manifest.pop("object_folders", []))
            for p in folder.rglob("*.co")
        }
        manifest["launches"] = []
        for launch in launches:
            path, symbol, others = objects[launch["name"]]
            record = save_object(path, symbol, target, output)
            if others:
                record["same_kernel_in"] = others
            # Assembly kernels are committed as code objects. HIP kernels are built.
            source = committed.get(record["code_object_sha256"])
            manifest["launches"].append(launch | record | {"repository_object": source})
    (output / "capture.json").write_text(json.dumps(manifest, indent=1) + "\n")
    capture_paths.write_sums(output)
    errors = {
        label: row.get("relative_error", row.get("error", row.get("observed_values")))
        for label, row in manifest["comparison"].items()
    }
    print(manifest["status"], name, names, errors, flush=True)
    return manifest["status"] != "passed"


def check_directory(directory):
    """Recheck one stored case without a GPU."""
    sys.path.insert(0, str(LINT))
    from isa import InstructionIndex

    capture_paths.check_sums(directory)
    data = json.loads((directory / "capture.json").read_text())
    _, _, expected, entry = CASES[data["case"]]
    if data["entry"] != entry or data["target_id"].split(":")[0] != data["target"]:
        raise ValueError("unexpected target or entry")
    capture_paths.check_revision(data, {"git-head"})
    if SINGLE_TARGET.get(data["case"], data["target"]) != data["target"]:
        raise ValueError("this case does not exist on the target")
    if data["revision"] != REVISIONS.get(data["case"], data["revision"]):
        raise ValueError("this case needs a newer AITER")
    if not dispatch_matches([x["name"] for x in data["launches"]], expected):
        raise ValueError("missing or unexpected dispatch")
    isa = InstructionIndex(data["target"])
    for launch in data["launches"]:
        if not re.fullmatch("[a-f0-9]{64}", launch["code_object_sha256"]):
            raise ValueError("invalid code object digest")
        folder = directory / launch["code_object_sha256"]
        launch["abi"] = inspect_object(folder, launch, data["target"], isa)
    capture_paths.check_comparison(data)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--target", choices=BOTH)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--case", action="append", choices=CASES)
    parser.add_argument("--check", type=Path, action="append")
    parser.add_argument("--run", choices=CASES, help=argparse.SUPPRESS)
    args = parser.parse_args()
    if args.check:
        return capture_paths.report_checks(args.check, check_directory)
    if not args.target or not args.output:
        parser.error("--target and --output are required to capture")
    if args.run:
        return run_case(args.run, args.target, args.output)
    failed = False
    for name in args.case or default_cases(args.target):
        try:
            failed |= capture_case(name, args.target, args.output / name)
        except (OSError, ValueError, subprocess.CalledProcessError) as error:
            failed = True
            print("error", name, error, flush=True)
    return failed


if __name__ == "__main__":
    sys.exit(main())
