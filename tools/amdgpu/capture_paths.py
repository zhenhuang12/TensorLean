"""Capture further official AITER Triton paths and compare them with a reference.

Each case calls an unmodified AITER entry point, stores every code object it
launched, and compares all outputs with a separate float64 PyTorch computation.
capture.py keeps the fixed FA2 Delta sample that verify.py signs off against.

    capture_paths.py --target gfx942 --output DIR [--case NAME ...]
    capture_paths.py --check DIR
"""

import argparse
import contextlib
import hashlib
import importlib
import importlib.metadata
import importlib.util
import json
import os
import re
import sys
from datetime import datetime, timezone
from pathlib import Path

from capture import inspect_kernel, official_interface, save_kernel, sha256

LINT = Path(__file__).resolve().parents[2] / "scripts/lint"
SEED = 913
# Values that are recorded without a reference.
OBSERVED_ONLY = {
    "LSE without a visible key",
    "Y outside the groups",
    "CK validation",
}
FORWARD = ["attn_fwd"]
DECODE = ["_fwd_kernel_splitK", "_splitK_reduce"]
BACKWARD = ["attn_fwd", "_bwd_preprocess", "bwd_kernel_fused_noncausal"]
BACKWARD_CAUSAL = ["attn_fwd", "_bwd_preprocess", "bwd_kernel_fused_causal"]


# Reference mathematics. Nothing here is shared with AITER.


def attention_mask(rows, columns, causal=False, window=(-1, -1)):
    """True where query row i may read key column j.

    Row i is aligned with key i + columns - rows, as Attn.visible in the FA2
    specification states it.
    """
    import torch

    i = torch.arange(rows)[:, None] + columns - rows
    j = torch.arange(columns)[None, :]
    mask = torch.ones(rows, columns, dtype=torch.bool)
    if causal:
        mask &= j <= i
    if window[0] >= 0:
        mask &= j >= i - window[0]
    if window[1] >= 0:
        mask &= j <= i + window[1]
    return mask


def alibi_bias(rows, columns, slopes):
    """Minus slope times the distance to the bottom right diagonal, per head."""
    import torch

    i = torch.arange(rows)[:, None] + columns - rows
    distance = (i - torch.arange(columns)[None, :]).abs()
    return -slopes.double().cpu()[:, None, None] * distance


def attention_reference(q, k, v, mask, scale, dout=None, bias=0.0):
    """Attention of one sequence, laid out as [rows, heads, dim], in float64.

    Returns O and LSE, followed by dQ, dK, dV when an output gradient is given.
    Rows that may read no key have O = 0 and LSE = -inf.
    """
    import torch

    q, k, v = [x.detach().double().cpu() for x in (q, k, v)]
    scores = torch.einsum("ihd,jhd->hij", q, k) * scale + bias
    scores = scores.masked_fill(~mask, -torch.inf)
    lse = torch.logsumexp(scores, -1)
    weights = torch.nan_to_num(torch.exp(scores - lse[..., None]), nan=0.0)
    out = torch.einsum("hij,jhd->ihd", weights, v)
    if dout is None:
        return out, lse
    dout = dout.detach().double().cpu()
    d_weights = torch.einsum("ihd,jhd->hij", dout, v)
    mean = (weights * d_weights).sum(-1, keepdim=True)
    d_scores = weights * (d_weights - mean) * scale
    return (
        out,
        lse,
        torch.einsum("hij,jhd->ihd", d_scores, k),
        torch.einsum("hij,ihd->jhd", d_scores, q),
        torch.einsum("hij,ihd->jhd", weights, dout),
    )


def compare(observed, expected, relative):
    """Compare with a relative Frobenius bound. Infinities must match exactly."""
    import torch

    observed = observed.detach().double().cpu()
    expected = expected.detach().double().cpu()
    if observed.shape != expected.shape:
        raise ValueError(f"shape {observed.shape} differs from {expected.shape}")
    finite = torch.isfinite(expected)
    if not torch.equal(observed[~finite], expected[~finite]):
        raise ValueError("non-finite reference entries differ")
    if not torch.isfinite(observed[finite]).all():
        raise ValueError("non-finite output where the reference is finite")
    difference = observed[finite] - expected[finite]
    norm = expected[finite].norm().item()
    error = difference.norm().item()
    result = {
        "max_abs_error": difference.abs().max().item() if finite.any() else 0.0,
        "relative_error": error / norm if norm else error,
        "relative_bound": relative,
        "elements": observed.numel(),
    }
    if result["relative_error"] > relative:
        raise ValueError(f"reference mismatch: {result}")
    return result


# Cases. Each function runs an official entry point once and returns
# {output name: (observed, expected, relative bound)}.


def random_bf16(*shape):
    import torch

    return torch.randn(shape, device="cuda", dtype=torch.bfloat16)


def aiter(module):
    return importlib.import_module("aiter.ops.triton." + module)


def stack_reference(sequences):
    """Join per-sequence results along rows, and LSE along its row axis."""
    import torch

    parts = list(zip(*sequences))
    return [torch.cat(p, 1 if index == 1 else 0) for index, p in enumerate(parts)]


def forward_results(out, lse, expected):
    """O everywhere, LSE where a key is visible.

    For the other rows the FA2 forward specification demands LSE = +inf. What
    the kernel stores there is recorded, since it is not +inf.
    """
    import torch

    results = {"O": (out, expected[0], 1e-2)}
    visible = torch.isfinite(expected[1])
    lse = lse.cpu()
    results["LSE"] = (lse[visible], expected[1][visible], 5e-3)
    if not visible.all():
        results["LSE without a visible key"] = (lse[~visible], None, None)
    return results


def dense_forward(
    api, causal=False, window=(-1, -1), shape=(2, 201, 330, 2, 128), alibi=False
):
    import torch

    batch, rows, columns, heads, dim = shape
    q = random_bf16(batch, rows, heads, dim)
    k, v = [random_bf16(batch, columns, heads, dim) for _ in range(2)]
    scale = dim**-0.5
    slopes = torch.tensor([0.25 / 2**h for h in range(heads)]).cuda() if alibi else None
    out, lse, _, _ = api.fwd(
        q, k, v, None, slopes, 0.0, scale, causal, *window, 0.0, False
    )
    mask = attention_mask(rows, columns, causal, window)
    bias = alibi_bias(rows, columns, slopes) if alibi else 0.0
    expected = [
        torch.stack(p)
        for p in zip(
            *(
                attention_reference(q[b], k[b], v[b], mask, scale, bias=bias)
                for b in range(batch)
            )
        )
    ]
    mha = aiter("attention.mha")
    public = lambda: mha.flash_attn_func(
        *(q, k, v),
        causal=causal,
        window_size=window,
        alibi_slopes=slopes,
        return_lse=True,
    )
    return forward_results(out, lse, expected), (public, [out, lse])


def split_sequences(lengths_q, lengths_k):
    """Offsets of a packed batch with uneven sequence lengths."""
    import torch

    offsets = [
        torch.tensor([0, *lengths]).cumsum(0).int()
        for lengths in (lengths_q, lengths_k)
    ]
    ranges = [
        (slice(*offsets[0][i : i + 2].tolist()), slice(*offsets[1][i : i + 2].tolist()))
        for i in range(len(lengths_q))
    ]
    return [x.cuda() for x in offsets], ranges


def varlen_forward(api, lengths_k=(77, 256, 3)):
    lengths_q = [1, 130, 64]
    offsets, ranges = split_sequences(lengths_q, lengths_k)
    q = random_bf16(sum(lengths_q), 2, 128)
    k, v = [random_bf16(sum(lengths_k), 2, 128) for _ in range(2)]
    scale = 128**-0.5
    sizes = (max(lengths_q), max(lengths_k))
    out, lse, _, _ = api.varlen_fwd(
        *(q, k, v, None, *offsets, None, None, None, None, *sizes),
        *(0.0, scale, False, False, -1, -1, 0.0, False),
    )
    expected = stack_reference(
        attention_reference(
            q[a], k[b], v[b], attention_mask(a.stop - a.start, b.stop - b.start), scale
        )
        for a, b in ranges
    )
    mha = aiter("attention.mha")
    public = lambda: mha.flash_attn_varlen_func(
        q, k, v, *offsets, *sizes, return_lse=True
    )
    return forward_results(out, lse, expected), (public, [out, lse])


def backward_results(dout, out, lse, grads, delta, expected):
    delta_reference = (dout.double() * out.double()).sum(-1).cpu()
    return {
        **forward_results(out, lse, expected),
        "Delta": (delta, delta_reference, 1e-5),
        "dQ": (grads[0], expected[2], 2e-2),
        "dK": (grads[1], expected[3], 2e-2),
        "dV": (grads[2], expected[4], 2e-2),
    }


def public_gradients(function, q, k, v, dout):
    """Reach the same kernels through the differentiable public function."""
    inputs = [x.detach().clone().requires_grad_() for x in (q, k, v)]
    out = function(*inputs)
    out.backward(dout)
    return [out, *(x.grad for x in inputs)]


def dense_backward(api, causal=False):
    import torch

    batch, rows, columns = 2, 201, 330
    q, dout = [random_bf16(batch, rows, 2, 128) for _ in range(2)]
    k, v = [random_bf16(batch, columns, 2, 128) for _ in range(2)]
    scale = 128**-0.5
    options = (None, 0.0, scale, causal, -1, -1, 0.0, False)
    out, lse, _, _ = api.fwd(q, k, v, None, *options)
    *grads, delta = api.bwd(dout, q, k, v, out, lse, None, None, None, *options)
    mask = attention_mask(rows, columns, causal)
    expected = [
        torch.stack(p)
        for p in zip(
            *(
                attention_reference(q[b], k[b], v[b], mask, scale, dout[b])
                for b in range(batch)
            )
        )
    ]
    results = backward_results(dout, out, lse, grads, delta.transpose(1, 2), expected)
    mha = aiter("attention.mha")
    public = lambda: public_gradients(
        lambda *x: mha.flash_attn_func(*x, causal=causal), q, k, v, dout
    )
    return results, (public, [out, *grads])


def varlen_backward(api):
    lengths_q, lengths_k = [1, 130, 64], [77, 256, 3]
    offsets, ranges = split_sequences(lengths_q, lengths_k)
    q, dout = [random_bf16(sum(lengths_q), 2, 128) for _ in range(2)]
    k, v = [random_bf16(sum(lengths_k), 2, 128) for _ in range(2)]
    scale = 128**-0.5
    sizes = (max(lengths_q), max(lengths_k))
    options = (0.0, scale, False, False, -1, -1, 0.0, False)
    out, lse, _, _ = api.varlen_fwd(
        *(q, k, v, None, *offsets, None, None, None, None, *sizes), *options
    )
    *grads, delta = api.varlen_bwd(
        *(dout, q, k, v, out, lse, None, None, None, *offsets, None, *sizes), *options
    )
    expected = stack_reference(
        attention_reference(
            *(q[a], k[b], v[b]),
            attention_mask(a.stop - a.start, b.stop - b.start),
            scale,
            dout[a],
        )
        for a, b in ranges
    )
    results = backward_results(dout, out, lse, grads, delta.transpose(0, 1), expected)
    mha = aiter("attention.mha")
    public = lambda: public_gradients(
        lambda *x: mha.flash_attn_varlen_func(*x, *offsets, *sizes), q, k, v, dout
    )
    return results, (public, [out, *grads])


def kv_cache(
    api,
    batch=1,
    heads=2,
    columns=4096,
    append=0,
    used=None,
    function=None,
    **arguments,
):
    """Decode through a public function with the interface of FlashAttention.

    AITER picks the split count itself. used overrides the filled cache lengths.
    """
    import torch

    rows = 5
    used = used or [columns - append - 7 * b for b in range(batch)]
    function = function or aiter("attention.mha").flash_attn_with_kvcache
    q = random_bf16(batch, rows, heads, 128)
    k_cache, v_cache = [random_bf16(batch, columns, heads, 128) for _ in range(2)]
    k = random_bf16(batch, append, heads, 128) if append else None
    v = random_bf16(batch, append, heads, 128) if append else None
    keys, values = k_cache.clone(), v_cache.clone()
    scale = 128**-0.5
    expected = []
    for b, start in enumerate(used):
        stop = start + append
        if append:
            keys[b, start:stop], values[b, start:stop] = k[b], v[b]
        mask = attention_mask(rows, stop)
        expected.append(
            attention_reference(q[b], keys[b, :stop], values[b, :stop], mask, scale)
        )
    out, lse = function(
        *(q, k_cache, v_cache, k, v),
        cache_seqlens=torch.tensor(used, device="cuda", dtype=torch.int32),
        causal=False,
        return_softmax_lse=True,
        **arguments,
    )
    results = forward_results(out, lse, [torch.stack(p) for p in zip(*expected)])
    results["K cache"] = (k_cache, keys, 0.0)
    results["V cache"] = (v_cache, values, 0.0)
    return results, None


def bf16_gemm(api):
    x, w = random_bf16(200, 520), random_bf16(300, 520)
    out = aiter("gemm.basic.gemm_a16w16").gemm_a16w16(x, w)
    return {"Y": (out, x.double() @ w.double().T, 1e-2)}, None


def bf16_gemm_accumulate(api):
    """Y += X W^T into an fp32 Y. The pinned gfx942 revision lacks accumulate.

    The default tuning needs too much LDS on gfx942 when N is no multiple of 16.
    """
    import torch

    x, w = random_bf16(200, 520), random_bf16(304, 520)
    y = torch.randn(200, 304, device="cuda") * 32
    expected = y.double() + x.double() @ w.double().T
    out = aiter("gemm.basic.gemm_a16w16_atomic").gemm_a16w16_atomic(
        x, w, y=y, accumulate=True
    )
    return {"Y": (out, expected, 1e-5)}, None


def grouped_reference(x, w, counts):
    import torch

    parts = torch.split(x.double(), counts)
    return torch.cat([part @ w[g].double() for g, part in enumerate(parts)])


def bf16_grouped_gemm(api):
    import torch

    counts = [70, 0, 129]
    x, w = random_bf16(sum(counts), 512), random_bf16(len(counts), 512, 256)
    sizes = torch.tensor(counts, device="cuda", dtype=torch.int32)
    # The gfx942 revision keeps the module one level up.
    moved = importlib.util.find_spec("aiter.ops.triton.gmm") is None
    out = aiter("gemm.grouped.gmm" if moved else "gmm").gmm(x, w, sizes)
    return {"Y": (out, grouped_reference(x, w, counts), 1e-2)}, None


def fp8_codes(x, dtype=None):
    """Quantise to e4m3 with one scale for the whole tensor."""
    import torch

    dtype = dtype or torch.float8_e4m3fn
    scale = x.float().abs().max() / torch.finfo(dtype).max
    return (x.float() / scale).to(dtype), scale


def fp8_grouped_gemm(api):
    import torch

    counts, dim, columns = [70, 0, 129], 512, 256
    x, x_scale = fp8_codes(random_bf16(sum(counts), dim))
    w, w_scale = fp8_codes(random_bf16(len(counts), dim, columns))
    # One scale per 1x128 activation block and per 128x128 weight block.
    x_scales = x_scale * (1 + torch.rand(sum(counts), dim // 128, device="cuda"))
    w_scales = w_scale * (
        1 + torch.rand(len(counts), dim // 128, columns // 128, device="cuda")
    )
    offsets = torch.tensor([0, *counts], device="cuda").cumsum(0)
    out = importlib.import_module("aiter.ops.sonicmoe").grouped_gemm(
        x, w, offsets, A_scale=x_scales, B_scale=w_scales, out_dtype=torch.bfloat16
    )
    real_x = x.double() * x_scales.double().repeat_interleave(128, 1)
    real_w = w.double() * w_scales.double().repeat_interleave(128, 1).repeat_interleave(
        128, 2
    )
    return {"Y": (out, grouped_reference(real_x, real_w, counts), 1e-2)}, None


def mqa_logits(api):
    import torch

    rows, heads, dim, columns = 61, 32, 128, 1025
    q, _ = fp8_codes(random_bf16(rows, heads, dim))
    kv, scale = fp8_codes(random_bf16(columns, dim))
    scales = scale * (1 + torch.rand(columns, device="cuda"))
    weights = torch.rand(rows, heads, device="cuda")
    starts = torch.arange(rows, device="cuda", dtype=torch.int32)
    ends = starts + 900
    ends[3] = starts[3]
    out = aiter("attention.fp8_mqa_logits").fp8_mqa_logits(
        q, kv, scales, weights, starts, ends
    )
    scores = torch.einsum("mhd,nd->mhn", q.double(), kv.double() * scales[:, None])
    expected = (scores.relu() * weights.double()[..., None]).sum(1)
    column = torch.arange(columns, device="cuda")[None]
    inside = (column >= starts[:, None]) & (column < ends[:, None])
    expected = expected.masked_fill(~inside, -torch.inf)
    return {"logits": (out, expected, 1e-2)}, None


def fa3_interface(api):
    return importlib.import_module(api.__name__.replace("interface_v2", "interface_v3"))


def native_fp8():
    """The e4m3 encoding that the MFMA instructions of the device read."""
    import torch

    native = torch.cuda.get_device_properties(0).gcnArchName.startswith("gfx942")
    return torch.float8_e4m3fnuz if native else torch.float8_e4m3fn


def fa3_backward(api, causal=False, window=(-1, -1), kv_heads=2):
    """FA3 forward, then backward into gradients the caller provides."""
    import torch

    batch, rows, columns, heads, dim = 2, 201, 330, 2, 128
    q, dout = [random_bf16(batch, rows, heads, dim) for _ in range(2)]
    k, v = [random_bf16(batch, columns, kv_heads, dim) for _ in range(2)]
    module = fa3_interface(api)
    scale = dim**-0.5
    out, lse, _, _ = module.fwd(
        *(q, k, v),
        *[None] * 17,
        *[None] * 3,
        *(scale, causal, *window, 0, 0.0, False),
    )
    grads = [torch.empty_like(x) for x in (q, k, v)]
    (delta,) = module.bwd(
        *(dout, q, k, v, out, lse, *grads),
        *[None] * 6,
        *(scale, causal, *window, 0.0, False),
    )
    mask = attention_mask(rows, columns, causal, window)
    share = heads // kv_heads
    sequences = []
    for b in range(batch):
        wide = [x[b].repeat_interleave(share, 1) for x in (k, v)]
        row = attention_reference(q[b], *wide, mask, scale, dout[b])
        # Query heads that share a key head add up their gradients.
        shared = [x.unflatten(1, (kv_heads, share)).sum(2) for x in row[3:]]
        sequences.append([*row[:3], *shared])
    expected = [torch.stack(p) for p in zip(*sequences)]
    return backward_results(
        dout, out, lse, grads, delta.transpose(1, 2), expected
    ), None


def fa3_paged_decode(api, fp8=False):
    """FA3 decode from a cache of shuffled pages."""
    import torch

    batch, rows, heads, dim, page, pages = 2, 5, 2, 128, 64, 16
    used = [1000, 700]
    q = random_bf16(batch, rows, heads, dim)
    k, v = [random_bf16(batch * pages, page, heads, dim) for _ in range(2)]
    real, extra = [x.double() for x in (q, k, v)], [None] * 3
    output = None
    if fp8:
        codes = [fp8_codes(x, native_fp8()) for x in (q, k, v)]
        q, k, v = [x for x, _ in codes]
        real = [x.double() * s for x, s in codes]
        extra = [s.expand(batch, heads).contiguous() for _, s in codes]
        output = torch.empty(
            batch, rows, heads, dim, device="cuda", dtype=torch.bfloat16
        )
    table = torch.randperm(batch * pages).view(batch, pages).int().cuda()
    lengths = torch.tensor(used, device="cuda", dtype=torch.int32)
    scale = dim**-0.5
    out, lse, _, _ = fa3_interface(api).fwd(
        *(q, k, v, None, None, None, output),
        *(None, None, None, None, lengths, None, None),
        *(table, None, None, None, None, None),
        *extra,
        *(scale, False, -1, -1, 0, 0.0, False),
    )
    expected = []
    for b, length in enumerate(used):
        keys, values = [x[table[b].long()].flatten(0, 1)[:length] for x in real[1:]]
        mask = attention_mask(rows, length)
        expected.append(attention_reference(real[0][b], keys, values, mask, scale))
    results = forward_results(out, lse, [torch.stack(p) for p in zip(*expected)])
    if fp8:
        results["O"] = (*results["O"][:2], 5e-2)
    return results, None


def fp8_blockscale_gemm(api):
    """Y = X W^T with one scale per 1x128 block of X and 128x128 block of W."""
    import torch

    rows, columns, dim = 200, 256, 512
    x, x_scale = fp8_codes(random_bf16(rows, dim), native_fp8())
    w, w_scale = fp8_codes(random_bf16(columns, dim), native_fp8())
    x_scales = x_scale * (1 + torch.rand(rows, dim // 128, device="cuda"))
    w_scales = w_scale * (1 + torch.rand(columns // 128, dim // 128, device="cuda"))
    out = aiter("gemm.basic.gemm_a8w8_blockscale").gemm_a8w8_blockscale(
        x, w, x_scales, w_scales
    )
    real_x = x.double() * x_scales.double().repeat_interleave(128, 1)
    real_w = w.double() * w_scales.double().repeat_interleave(128, 0).repeat_interleave(
        128, 1
    )
    return {"Y": (out, real_x @ real_w.T, 1e-2)}, None


def paged_mqa_logits(api):
    """Paged MQA logits. Each row of a batch ends one token later than the last."""
    import torch

    lengths, steps, heads, dim, page = (3000, 257, 64, 3), 3, 32, 128, 64
    batch, longest = len(lengths), 3072
    pages = longest // page
    blocks = batch * pages
    q = random_bf16(batch, steps, heads, dim).to(native_fp8())
    kv = random_bf16(blocks, page, dim).to(native_fp8())
    scales = 0.25 + torch.rand(blocks, page, device="cuda")
    weights = torch.randn(batch * steps, heads, device="cuda")
    cache = torch.empty(blocks, page * (dim + 4), dtype=torch.uint8, device="cuda")
    cache[:, : page * dim] = kv.reshape(blocks, -1).view(torch.uint8)
    cache[:, page * dim :] = scales.view(torch.uint8)
    table = torch.randperm(blocks).view(batch, pages).int().cuda()
    out = torch.full((batch * steps, longest), -torch.inf, device="cuda")
    aiter("attention.pa_mqa_logits").deepgemm_fp8_paged_mqa_logits(
        *(q, cache.view(blocks, page, 1, dim + 4), weights, out),
        torch.tensor(lengths, device="cuda", dtype=torch.int32),
        *(table, longest),
        KVBlockSize=page,
    )
    expected = torch.full(out.shape, -torch.inf, dtype=torch.float64)
    for b, length in enumerate(lengths):
        keys = (kv.double() * scales.double()[..., None])[table[b].long()].flatten(0, 1)
        for step in range(steps):
            row = b * steps + step
            visible = max(0, length - steps + 1 + step)
            scores = (q[b, step].double() @ keys[:visible].T).relu()
            expected[row, :visible] = weights[row].double() @ scores
    return {"logits": (out, expected, 1e-2)}, None


def fa3_fp8_forward(api):
    """FA3 forward on e4m3 inputs with BF16 output."""
    import torch

    batch, rows, columns, heads, dim = 2, 201, 330, 2, 128
    dtype = native_fp8()
    q, q_scale = fp8_codes(random_bf16(batch, rows, heads, dim), dtype)
    k, k_scale = fp8_codes(random_bf16(batch, columns, heads, dim), dtype)
    v, v_scale = fp8_codes(random_bf16(batch, columns, heads, dim), dtype)
    descales = [
        s.expand(batch, heads).contiguous() for s in (q_scale, k_scale, v_scale)
    ]
    scale = dim**-0.5
    out, lse, _, _ = fa3_interface(api).fwd(
        *(q, k, v, None, None, None),
        torch.empty(batch, rows, heads, dim, device="cuda", dtype=torch.bfloat16),
        *[None] * 13,
        *descales,
        *(scale, False, -1, -1, 0, 0.0, False),
    )
    real = [x.double() * s for x, s in ((q, q_scale), (k, k_scale), (v, v_scale))]
    mask = attention_mask(rows, columns)
    expected = [
        torch.stack(p)
        for p in zip(
            *(
                attention_reference(*(x[b] for x in real), mask, scale)
                for b in range(batch)
            )
        )
    ]
    # P is quantised to e4m3 inside the kernel, so O carries a larger error.
    return {
        "O": (out, expected[0], 5e-2),
        "LSE": (lse, expected[1], 5e-3),
    }, None


BOTH = ("gfx950", "gfx942")
# name: (function, options, expected symbols or prefixes, targets, entry point)
CASES = {
    "fa2-fwd": (dense_forward, {}, FORWARD, BOTH, "interface_v2.fwd"),
    "fa2-fwd-causal": (
        dense_forward,
        {"causal": True},
        FORWARD,
        BOTH,
        "interface_v2.fwd",
    ),
    "fa2-fwd-window": (
        dense_forward,
        {"window": (40, 9)},
        FORWARD,
        BOTH,
        "interface_v2.fwd",
    ),
    "fa2-fwd-causal-masked-rows": (
        dense_forward,
        {"causal": True, "shape": (2, 330, 201, 2, 128)},
        FORWARD,
        BOTH,
        "interface_v2.fwd",
    ),
    "fa2-varlen-fwd": (varlen_forward, {}, FORWARD, BOTH, "interface_v2.varlen_fwd"),
    "fa2-varlen-fwd-empty-keys": (
        varlen_forward,
        {"lengths_k": (77, 0, 3)},
        FORWARD,
        BOTH,
        "interface_v2.varlen_fwd",
    ),
    "fa2-kvcache-split": (kv_cache, {}, DECODE, BOTH, "flash_attn_with_kvcache"),
    "fa2-kvcache-one-split": (
        kv_cache,
        {"batch": 8, "columns": 64},
        DECODE,
        BOTH,
        "flash_attn_with_kvcache",
    ),
    "fa2-kvcache-append": (
        kv_cache,
        {"batch": 2, "columns": 1024, "append": 3},
        DECODE,
        BOTH,
        "flash_attn_with_kvcache",
    ),
    "fa2-bwd": (dense_backward, {}, BACKWARD, BOTH, "interface_v2.bwd"),
    "fa2-bwd-causal": (
        dense_backward,
        {"causal": True},
        BACKWARD_CAUSAL,
        BOTH,
        "interface_v2.bwd",
    ),
    "fa2-varlen-bwd": (varlen_backward, {}, BACKWARD, BOTH, "interface_v2.varlen_bwd"),
    "fa3-fp8-fwd": (fa3_fp8_forward, {}, FORWARD, BOTH, "interface_v3.fwd"),
    "fa2-fwd-causal-window-alibi": (
        dense_forward,
        {"causal": True, "window": (40, -1), "alibi": True},
        FORWARD,
        BOTH,
        "interface_v2.fwd",
    ),
    "fa3-bwd": (fa3_backward, {}, BACKWARD, BOTH, "interface_v3.bwd"),
    "fa3-bwd-causal": (
        fa3_backward,
        {"causal": True},
        BACKWARD_CAUSAL,
        BOTH,
        "interface_v3.bwd",
    ),
    "fa3-bwd-window": (
        fa3_backward,
        {"window": (40, 9)},
        BACKWARD,
        BOTH,
        "interface_v3.bwd",
    ),
    "fa3-bwd-causal-window": (
        fa3_backward,
        {"causal": True, "window": (40, -1)},
        BACKWARD_CAUSAL,
        BOTH,
        "interface_v3.bwd",
    ),
    "fa3-bwd-shared-heads": (
        fa3_backward,
        {"kv_heads": 1},
        BACKWARD,
        BOTH,
        "interface_v3.bwd",
    ),
    "fa3-paged-decode": (fa3_paged_decode, {}, DECODE, BOTH, "interface_v3.fwd"),
    "fa3-paged-decode-fp8": (
        fa3_paged_decode,
        {"fp8": True},
        DECODE,
        BOTH,
        "interface_v3.fwd",
    ),
    "gemm-fp8-blockscale": (
        fp8_blockscale_gemm,
        {},
        ["_gemm_a8w8_blockscale"],
        BOTH,
        "gemm_a8w8_blockscale",
    ),
    "paged-mqa-logits": (
        paged_mqa_logits,
        {},
        [("_deepgemm_fp8_paged_mqa_logits", "_gluon_deepgemm_fp8_paged_mqa_logits")],
        BOTH,
        "deepgemm_fp8_paged_mqa_logits",
    ),
    "gemm-bf16": (bf16_gemm, {}, ["_gemm_a16_w16_kernel"], BOTH, "gemm_a16w16"),
    "gemm-bf16-accumulate": (
        bf16_gemm_accumulate,
        {},
        ["_gemm_a16_w16_atomic_kernel"],
        BOTH,
        "gemm_a16w16_atomic",
    ),
    "gmm-bf16": (bf16_grouped_gemm, {}, ["gmm_kernel"], BOTH, "gmm"),
    "grouped-gemm-fp8": (
        fp8_grouped_gemm,
        {},
        ["_grouped_gemm_kernel"],
        ("gfx950",),
        "sonicmoe.grouped_gemm",
    ),
    "mqa-logits": (
        mqa_logits,
        {},
        [("_fp8_mqa_logits_kernel", "_gluon_fp8_mqa_logits_kernel")],
        BOTH,
        "fp8_mqa_logits",
    ),
}


# Recording.


def describe(value):
    """A launch argument as JSON. Tensors keep their layout, not their address."""
    import torch

    if isinstance(value, torch.Tensor):
        return {
            "tensor": str(value.dtype),
            "shape": list(value.shape),
            "stride": list(value.stride()),
            "address_mod_256": value.data_ptr() % 256,
        }
    if value is None or isinstance(value, (bool, int, float, str)):
        return value
    return repr(value)


class Recorder:
    """Observe Triton launches without changing what is launched."""

    def __init__(self):
        self.kernels = {}
        self.launches = []
        self.pending = None

    def loaded(self, module, function, name, group, key):
        self.kernels[function] = (name, group)

    def launched(self, metadata):
        event = metadata.get()
        name, group = self.kernels[event["function"]]
        if name != event["name"] or self.pending is None:
            raise ValueError("launch differs from the loaded kernel")
        self.launches.append({"symbol": name, "group": group, **self.pending})
        self.pending = None

    @contextlib.contextmanager
    def loading(self):
        """Follow kernel loads. Later cases reuse kernels an earlier one loaded."""
        import triton

        hook = triton.knobs.runtime.kernel_load_end_hook
        hook.add(self.loaded)
        try:
            yield
        finally:
            hook.remove(self.loaded)

    @contextlib.contextmanager
    def recording(self):
        """Record each launch with its resolved grid and bound arguments."""
        import triton
        from triton.compiler.compiler import CompiledKernel

        original = CompiledKernel.launch_metadata

        def launch_metadata(kernel, grid, stream, *args):
            names = kernel.src.fn.arg_names
            self.pending = {
                "grid": [int(n) for n in grid],
                "arguments": {n: describe(a) for n, a in zip(names, args, strict=True)},
            }
            return original(kernel, grid, stream, *args)

        self.launches = []
        hook = triton.knobs.runtime.launch_enter_hook
        CompiledKernel.launch_metadata = launch_metadata
        hook.add(self.launched)
        try:
            yield self.launches
        finally:
            hook.remove(self.launched)
            CompiledKernel.launch_metadata = original


def symbols_match(symbols, expected):
    return len(symbols) == len(expected) and all(
        symbol.startswith(prefix) for symbol, prefix in zip(symbols, expected)
    )


def launch_identity(launch):
    """What two calls must share to have launched the same kernel the same way."""
    arguments = {
        name: {k: v for k, v in value.items() if k != "address_mod_256"}
        if isinstance(value, dict)
        else value
        for name, value in launch["arguments"].items()
    }
    return launch["symbol"], launch["group"], launch["grid"], arguments


def check_public_entry(recorder, public, outputs, launches):
    """The public mha.py function must launch the same kernels and agree bitwise."""
    import torch

    mha = aiter("attention.mha")
    previous = mha._MHA_IMPL
    mha.mha_set_impl("dao_ai")
    try:
        public()
        with recorder.recording() as repeated:
            results = public()
    finally:
        mha.mha_set_impl(previous)
    if list(map(launch_identity, repeated)) != list(map(launch_identity, launches)):
        raise ValueError("the public entry launched different kernels")
    for observed, expected in zip(results, outputs, strict=True):
        if not torch.equal(observed.detach(), expected):
            raise ValueError("the public entry returned a different result")
    return 'mha_set_impl("dao_ai"), same launches and bitwise equal outputs'


def tensor_sha256(value):
    import torch

    data = value.detach().contiguous().view(torch.uint8).cpu().numpy().tobytes()
    return hashlib.sha256(data).hexdigest()


def write_sums(directory):
    files = sorted(p for p in directory.rglob("*") if p.is_file())
    rows = [f"{sha256(p)}  {p.relative_to(directory)}\n" for p in files]
    (directory / "SHA256SUMS").write_text("".join(rows))


def capture_case(name, target, output, environment, api, recorder):
    import torch

    function, options, expected_symbols, _, entry = CASES[name]

    def invoke():
        torch.manual_seed(SEED)
        return function(api, **options)

    # Autotuning may launch candidates. Record the call after it.
    invoke()
    with recorder.recording() as launches:
        results, public = invoke()
        torch.cuda.synchronize()
    symbols = [launch["symbol"] for launch in launches]
    if not symbols_match(symbols, expected_symbols):
        raise ValueError(f"unexpected dispatch: {symbols}")
    public_entry = check_public_entry(recorder, *public, launches) if public else entry

    output.mkdir(parents=True)
    records = []
    for launch in launches:
        record = save_kernel(launch["group"], launch["symbol"], target, output)
        records.append(
            record | {"grid": launch["grid"], "arguments": launch["arguments"]}
        )
    # Keep the numeric result next to the kernels, whatever it is.
    comparison, failures = {}, []
    for label, (observed, reference, bound) in results.items():
        if reference is None:
            values = sorted(set(map(str, observed.flatten().tolist())))
            comparison[label] = {"observed_values": values}
            continue
        try:
            comparison[label] = compare(observed, reference, bound)
        except ValueError as error:
            comparison[label] = {"error": str(error)}
            failures.append(label)
        comparison[label]["output_sha256"] = tensor_sha256(observed)
    manifest = environment | {
        "utc": datetime.now(timezone.utc).isoformat(),
        "case": name,
        "entry": entry,
        "public_entry": public_entry,
        "options": options,
        "seed": SEED,
        "launches": records,
        "reference": "float64 PyTorch on CPU or GPU, independent of AITER",
        "comparison": comparison,
        "status": "failed" if failures else "passed",
    }
    (output / "capture.json").write_text(json.dumps(manifest, indent=1) + "\n")
    write_sums(output)
    return manifest


def environment_record(target):
    import torch
    import triton

    if not torch.version.hip or not torch.cuda.is_available():
        raise RuntimeError("ROCm PyTorch and a visible AMD GPU are required")
    device = torch.cuda.get_device_properties(torch.cuda.current_device())
    if device.gcnArchName.split(":")[0] != target or os.environ.get(
        "HSA_OVERRIDE_GFX_VERSION"
    ):
        raise ValueError(f"expected native {target}, detected {device.gcnArchName}")
    api, revision, hashes, trees, method = official_interface()
    # These cases use files outside the two pinned trees, so the whole
    # installed package has to be tied to the revision.
    if method not in {"git-head", "pep610"}:
        raise ValueError(f"AITER revision is not verified: {method}")
    return api, {
        "target": target,
        "device": device.name,
        "target_id": device.gcnArchName,
        "torch": torch.__version__,
        "triton": triton.__version__,
        "hip": torch.version.hip,
        "repository": "ROCm/aiter",
        "backend": "triton",
        "revision": revision,
        "revision_method": method,
        "verified_revision": revision,
        "source_sha256": hashes,
        "source_trees": trees,
    }


# Offline check.


def check_sums(directory):
    """Every file is listed in SHA256SUMS with its digest, and none is missing."""
    listed = {}
    for line in (directory / "SHA256SUMS").read_text().splitlines():
        digest, name = line.split("  ", 1)
        listed[name] = digest
    present = {
        str(p.relative_to(directory)): sha256(p)
        for p in directory.rglob("*")
        if p.is_file() and p.name != "SHA256SUMS"
    }
    if listed != present:
        raise ValueError("files differ from SHA256SUMS")


def check_revision(data, methods):
    """Captures before 2027 have no verified_revision, which production contracts require."""
    if (
        data["revision_method"] not in methods
        or data.get("verified_revision", data["revision"]) != data["revision"]
    ):
        raise ValueError("source revision is not verified")


def check_comparison(data):
    if data["status"] != "passed":
        raise ValueError("recorded reference comparison failed")
    for label, row in data["comparison"].items():
        if label in OBSERVED_ONLY and "observed_values" in row:
            continue
        if not row["relative_error"] <= row["relative_bound"]:
            raise ValueError(f"recorded error exceeds its bound: {label}")


def check_directory(directory):
    """Recheck one stored case: file digests, symbols, code objects and result."""
    sys.path.insert(0, str(LINT))
    from isa import InstructionIndex

    check_sums(directory)
    data = json.loads((directory / "capture.json").read_text())
    _, _, expected_symbols, targets, entry = CASES[data["case"]]
    if data["target"] not in targets or data["entry"] != entry:
        raise ValueError("unexpected target or entry")
    if data["target_id"].split(":")[0] != data["target"]:
        raise ValueError("capture target mismatch")
    check_revision(data, {"git-head", "pep610"})
    if not symbols_match([x["symbol"] for x in data["launches"]], expected_symbols):
        raise ValueError("missing or unexpected dispatch")
    isa = InstructionIndex(data["target"])
    for launch in data["launches"]:
        if not re.fullmatch("[a-f0-9]{64}", launch["code_object_sha256"]):
            raise ValueError("invalid code object digest")
        folder = directory / launch["code_object_sha256"]
        launch["abi"] = inspect_kernel(folder, launch, data["target"], isa)
    check_comparison(data)
    return data


def report_checks(directories, check):
    """Print one line per stored case and tell whether any was rejected."""
    failed = False
    for directory in directories:
        try:
            data = check(directory)
            sizes = [x["abi"]["code_bytes"] for x in data["launches"]]
            print(f"passed {directory} code bytes {sizes}")
        except (OSError, KeyError, ValueError) as error:
            failed = True
            print(f"failed {directory}: {error}")
    return failed


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--target", choices=BOTH)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--case", action="append", choices=CASES)
    parser.add_argument("--check", type=Path, action="append")
    args = parser.parse_args()
    if args.check:
        return report_checks(args.check, check_directory)
    if not args.target or not args.output:
        parser.error("--target and --output are required to capture")
    failed = False
    api, environment = environment_record(args.target)
    recorder = Recorder()
    with recorder.loading():
        for name in args.case or CASES:
            if args.target not in CASES[name][3]:
                continue
            try:
                manifest = capture_case(
                    name, args.target, args.output / name, environment, api, recorder
                )
                errors = {
                    label: row.get(
                        "relative_error", row.get("error", row.get("observed_values"))
                    )
                    for label, row in manifest["comparison"].items()
                }
                print(manifest["status"], name, errors, flush=True)
                failed |= manifest["status"] != "passed"
            except Exception as error:  # noqa: BLE001  Continue with the other cases.
                failed = True
                print("error", name, type(error).__name__, error, flush=True)
    return failed


if __name__ == "__main__":
    sys.exit(main())
