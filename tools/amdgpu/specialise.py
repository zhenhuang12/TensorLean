"""Compile AITER's _bwd_preprocess for every way Triton can specialise its arguments.

Run inside the capture image with a clean AITER worktree. No GPU is needed except for `dispatch`.
The source path is part of the debug strings of a code object, so digests match a dispatched run only
if the worktree has the same path.

    specialise.py table --target gfx942 --aiter /tmp/aiter-clean > table.json
    specialise.py exhaustive --target gfx942 --aiter /tmp/aiter-clean
    specialise.py wide --target gfx942 --aiter /tmp/aiter-clean > wide.jsonl
    specialise.py dispatch --target gfx942 --aiter /tmp/aiter-clean > runs.jsonl
    specialise.py wrap --target gfx942 --aiter /tmp/aiter-clean

`table` compiles one member of each variant that specs/AMDGPU/AITER/BwdPreprocessSelect.lean lists, in
its order. `exhaustive` compiles every combination of 32-bit argument kinds and checks that the
variant determines the code object. `wide` compiles the combinations with 64-bit integers that occur without
a large storage. `dispatch` launches the kernel through AITER for many inputs and
prints the variant, config and digest of each launch. `wrap` calls AITER with 2^31 elements.
"""

import argparse
import hashlib
import importlib
import itertools
import json
import multiprocessing
import os
import shutil
import sys
import types

HEADS = (104, 112, 120, 128)
# Configs by target: compute units of a device that uses them, and their place in its list. Together
# they are `allConfigs` of BwdPreprocessSelect.lean, in its order.
CONFIGS = {
    "gfx942": [(228, 0), (228, 1), (228, 2), (304, 1)],
    "gfx950": [(256, 0), (256, 1), (256, 2)],
}
PACKAGE = "aiter.ops.triton._triton_kernels.flash_attn_triton_amd."
KERNEL = "_bwd_preprocess"


# Argument kinds: "1" is a constant, "D" is divisible by 16, "N" is not. Pointers add "S" for
# `tt.pointer_range`. "WD" and "WN" are 64-bit integers.


def variants():
    """`variants` of BwdPreprocessSelect.lean."""
    yes_no = (True, False)
    for head, *flags in itertools.product(HEADS, *[yes_no] * 5):
        lengths = ["single", "oneQuery", "general"]
        if not flags[3] and not flags[4]:
            lengths.append("multiple")
        lengths += itertools.product(yes_no, repeat=3)
        for length in lengths:
            yield (head, *flags, length)


def variant_of(kinds):
    """The variant of one combination of argument kinds."""
    out, d_out, delta = ("S" in kinds[name] for name in ("Out", "DO", "Delta"))
    divisible = [
        all(kinds[prefix + axis] == "D" for axis in "bhm")
        for prefix in ("stride_o", "stride_do")
    ]
    longest = kinds["max_seqlen_q"]
    if kinds["cu_seqlens_q"] is not None:
        lengths = (
            kinds["stride_delta_h"] == "1",
            longest == "1",
            "S" in kinds["cu_seqlens_q"],
        )
    elif kinds["stride_delta_b"] == "1":
        lengths = "single"
    elif longest == "1":
        lengths = "oneQuery"
    elif not any(divisible) and longest == "D":
        lengths = "multiple"
    else:
        lengths = "general"
    return (kinds["ACTUAL_HEAD_DIM_V"], out, d_out, delta, *divisible, lengths)


def make_kinds(head, pointers, out, d_out, batch, rows, longest, offsets):
    """Kinds of all arguments. `offsets` is None for a dense batch."""
    kinds = {
        "Out": "D" + "S" * pointers[0],
        "DO": "D" + "S" * pointers[1],
        "Delta": "D" + "S" * pointers[2],
        "stride_delta_b": batch,
        "stride_delta_h": rows,
        "max_seqlen_q": longest,
        "cu_seqlens_q": offsets,
        "HEAD_DIM_V": 128,
        "ACTUAL_HEAD_DIM_V": head,
        "IS_VARLEN": offsets is not None,
        "IS_FP8": False,
    }
    kinds |= dict.fromkeys(("stride_od", "stride_dod", "stride_delta_m"), "1")
    kinds |= {"stride_o" + axis: kind for axis, kind in zip("bhm", out)}
    kinds |= {"stride_do" + axis: kind for axis, kind in zip("bhm", d_out)}
    return kinds


def representative(variant):
    head, *pointers, out, d_out, lengths = variant
    strides = ["DDD" if divisible else "DND" for divisible in (out, d_out)]
    if isinstance(lengths, str):
        batch, longest = {
            "single": "11",
            "oneQuery": "N1",
            "general": "NN",
            "multiple": "DD",
        }[lengths]
        return make_kinds(head, pointers, *strides, batch, longest, longest, None)
    one_row, one_longest, near = lengths
    kinds = ["1" if one else "N" for one in (one_row, one_longest)]
    return make_kinds(head, pointers, *strides, "D", *kinds, "D" + "S" * near)


def combinations():
    """Every combination of kinds with 32-bit integers that the domain allows."""
    yes_no = (True, False)
    # A dense batch has a Delta batch stride of heads times queries.
    dense = [("1", "1"), ("D", "1"), ("N", "1"), ("D", "D"), ("D", "N"), ("N", "N")]
    for head, pointers in itertools.product(HEADS, itertools.product(yes_no, repeat=3)):
        for strides in itertools.product("DN", repeat=6):
            for batch, longest in dense:
                yield make_kinds(
                    *(head, pointers, strides[:3], strides[3:]),
                    *(batch, longest, longest, None),
                )
        for strides in itertools.product("DN", repeat=4):
            for rows, longest in itertools.product("1DN", repeat=2):
                for offsets in ("DS", "NS", "D", "N"):
                    yield make_kinds(
                        *(head, pointers, "D" + "".join(strides[:2])),
                        *("D" + "".join(strides[2:]), "D", rows, longest, offsets),
                    )


def wide_combinations(head):
    """Every combination with a 64-bit integer where no storage has more than 2^31 - 1 bytes.

    Such an integer is the stride of a dimension with one element, any stride of a batch without rows, or
    the `max_seqlen_q` of a varlen batch."""
    narrow, every = ("D", "N"), ("D", "N", "WD", "WN")
    near = (True, True, True)
    # Kinds of the two Delta strides, and which of the head and query strides may be wide.
    dense = [
        *(("1", "1", True, True), ("D", "1", False, True), ("N", "1", False, True)),
        *(("D", "D", True, False), ("N", "N", True, False), ("D", "N", False, False)),
    ]
    for batch, longest, heads, queries in dense:
        axes = (every, every if heads else narrow, every if queries else narrow)
        for strides in itertools.product(*axes, *axes):
            if any(kind[0] == "W" for kind in strides):
                yield make_kinds(
                    *(head, near, strides[:3], strides[3:]),
                    *(batch, longest, longest, None),
                )
    for rows, queries in (("1", True), ("D", True), ("D", False), ("N", False)):
        axes = (every, every if queries else narrow)
        for strides in itertools.product(*axes, *axes):
            for longest in ("1", *every):
                if not any(kind[0] == "W" for kind in (*strides, longest)):
                    continue
                for offsets in ("DS", "NS", "D", "N"):
                    yield make_kinds(
                        *(head, near, ("D", *strides[:2])),
                        *(("D", *strides[2:]), "D", rows, longest, offsets),
                    )


# Compilation with Triton's own code, for a device that need not be present.


class AbsentDevice:
    """The device that AITER and Triton ask for while they compile."""

    def __init__(self, target):
        self.target = target

    def get_current_target(self):
        from triton.backends.compiler import GPUTarget

        return GPUTarget("hip", self.target, 64)

    def get_current_device(self):
        return 0


def load_kernel(target, compute_units):
    """AITER's module for a device with this many compute units. One process loads one."""
    import torch
    from triton.runtime import driver

    torch.cuda.current_device = lambda: 0
    torch.cuda.get_device_properties = lambda *_: types.SimpleNamespace(
        multi_processor_count=compute_units
    )
    driver.set_active(AbsentDevice(target))
    # Importing the package itself would build its native extension.
    spec = importlib.util.find_spec("aiter")
    package = types.ModuleType("aiter")
    package.__path__, package.__spec__ = list(spec.submodule_search_locations), spec
    sys.modules["aiter"] = package
    return getattr(importlib.import_module(PACKAGE + "bwd"), KERNEL)


def compile_kinds(kernel, target, kinds, config):
    from triton.backends.compiler import GPUTarget
    from triton.compiler import compile as triton_compile
    from triton.compiler import make_backend
    from triton.compiler.compiler import ASTSource

    options = config.all_kwargs()
    kinds = kinds | {"PRE_BLOCK": options.pop("PRE_BLOCK")}
    options |= {"debug": False, "instrumentation_mode": ""}
    types_of = {"Out": "*bf16", "DO": "*bf16", "Delta": "*fp32", "cu_seqlens_q": "*i32"}
    specialization, bound = [], {}
    for parameter in kernel.fn.params:
        name, kind = parameter.name, kinds[parameter.name]
        bound[name] = None
        if parameter.is_constexpr or kind is None:
            bound[name] = kind
            specialization.append(("constexpr", kind))
        elif kind == "1":
            bound[name] = 1
            specialization.append(("constexpr", 1))
        else:
            type_ = types_of.get(name, "i64" if "W" in kind else "i32")
            specialization.append((type_, kind.strip("WN")))
    device = GPUTarget("hip", target, 64)
    options, signature, constants, attributes = kernel.fn._pack_args(
        make_backend(device), options, bound, specialization, None
    )
    source = ASTSource(kernel.fn, signature, constants, attributes)
    return triton_compile(source, target=device, options=options.__dict__)


def digest(compiled):
    return hashlib.sha256(compiled.asm["hsaco"]).hexdigest()


def compile_job(job):
    index, kinds, config = job
    cache = f"{WORK['cache']}/{os.getpid()}"
    os.environ["TRITON_CACHE_DIR"] = cache
    compiled = compile_kinds(WORK["kernel"], WORK["target"], kinds, config)
    shutil.rmtree(cache, ignore_errors=True)
    return index, digest(compiled)


WORK = {}


def compile_all(target, compute_units, places, all_kinds, processes):
    """Digests of all kinds for some configs of one device, in a fresh process."""

    def child(connection):
        kernel = load_kernel(target, compute_units)
        WORK.update(kernel=kernel, target=target, cache="/dev/shm/specialise")
        jobs = [
            ((place, index), kinds, kernel.configs[place])
            for place in places
            for index, kinds in enumerate(all_kinds)
        ]
        with multiprocessing.get_context("fork").Pool(processes) as pool:
            connection.send(dict(pool.imap_unordered(compile_job, jobs, chunksize=32)))

    context = multiprocessing.get_context("fork")
    receive, send = context.Pipe(duplex=False)
    process = context.Process(target=child, args=(send,))
    process.start()
    send.close()
    try:
        result = receive.recv()
    finally:
        process.join()
    return result


def compile_configs(target, all_kinds, processes):
    """For each config of the target, the digests of all kinds."""
    result = []
    for compute_units, group in itertools.groupby(CONFIGS[target], lambda c: c[0]):
        places = [place for _, place in group]
        digests = compile_all(target, compute_units, places, all_kinds, processes)
        for place in places:
            result.append([digests[place, i] for i in range(len(all_kinds))])
    return result


def table(args):
    kinds = [representative(variant) for variant in variants()]
    if [variant_of(k) for k in kinds] != list(variants()):
        raise ValueError("a representative has another variant")
    json.dump(compile_configs(args.target, kinds, args.processes), sys.stdout)


def exhaustive(args):
    kinds = list(combinations())
    for place, digests in enumerate(
        compile_configs(args.target, kinds, args.processes)
    ):
        by_variant = {}
        for kind, code in zip(kinds, digests):
            by_variant.setdefault(variant_of(kind), set()).add(code)
        if set(by_variant) != set(variants()) or any(
            len(codes) != 1 for codes in by_variant.values()
        ):
            raise ValueError(f"config {place}: the variant does not determine the code")
        print(place, len(kinds), "combinations", len(by_variant), "variants")
        json.dump([by_variant[v].copy().pop() for v in variants()], sys.stdout)
        print()


def wide(args):
    """One line for each combination: its kinds and the digest for each config."""
    for head in HEADS if args.head is None else [args.head]:
        kinds = list(wide_combinations(head))
        digests = compile_configs(args.target, kinds, args.processes)
        for index, kind in enumerate(kinds):
            json.dump([kind, [column[index] for column in digests]], sys.stdout)
            print()


# Launches through AITER.


class Launched(Exception):
    """Raised at the launch after _bwd_preprocess, so that nothing else runs."""


class Observer:
    def __init__(self):
        from triton.compiler.compiler import CompiledKernel

        self.launches = []
        original = CompiledKernel.launch_metadata

        def launch_metadata(kernel, grid, stream, *arguments):
            if kernel.metadata.name != KERNEL:
                raise Launched
            names = kernel.src.fn.arg_names
            self.launches.append((dict(zip(names, arguments)), kernel))
            return original(kernel, grid, stream, *arguments)

        CompiledKernel.launch_metadata = launch_metadata

    def observe(self, call):
        """The launches of _bwd_preprocess in one call, autotuning included."""
        import torch

        self.launches.clear()
        try:
            call()
        except Launched:
            pass
        torch.cuda.synchronize()
        return list(self.launches)


def kind_of(value):
    if value is None or isinstance(value, bool):
        return value
    if isinstance(value, int):
        if not -(2**31) <= value < 2**31:
            raise ValueError("a 64-bit integer")
        return "1" if value == 1 else "D" if value % 16 == 0 else "N"
    near = value.untyped_storage().size() <= 2**31 - 1
    return ("N" if value.data_ptr() % 16 else "D") + "S" * near


def launched_variant(arguments):
    plain = ("HEAD_DIM_V", "ACTUAL_HEAD_DIM_V", "PRE_BLOCK")
    return variant_of(
        {name: v if name in plain else kind_of(v) for name, v in arguments.items()}
    )


def official_backward():
    return importlib.import_module(PACKAGE + "interface_v2")


def padded(shape, padding):
    """A tensor whose rows are followed by unused elements."""
    import torch

    full = (*shape[:-1], shape[-1] + padding)
    return torch.randn(full, device="cuda", dtype=torch.bfloat16)[..., : shape[-1]]


def call_dense(api, observer, head, paddings, queries, heads, batch=2):
    import torch

    zeros = lambda rows: torch.zeros(
        batch, rows, heads, head, device="cuda", dtype=torch.bfloat16
    )
    out, d_out = (padded((batch, queries, heads, head), p) for p in paddings)
    lse = torch.zeros(batch, heads, queries, device="cuda")
    options = (None, 0.0, head**-0.5, False, -1, -1, 0.0, False)
    launches = observer.observe(
        lambda: api.bwd(
            *(d_out, zeros(queries), zeros(16), zeros(16), out, lse),
            *(None, None, None),
            *options,
        )
    )
    return launches, (out.double() * d_out.double()).sum(-1).transpose(1, 2)


def call_packed(
    api, observer, head, paddings, lengths, heads, skip, longest=None, near=True
):
    """A varlen batch whose offsets start `skip` elements into their storage. `longest` is the
    `max_seqlen_q` of the call. The storage of the offsets has 2^31 bytes or more unless `near`."""
    import torch

    rows, keys = sum(lengths), 16 * len(lengths)
    zeros = lambda count: torch.zeros(
        count, heads, head, device="cuda", dtype=torch.bfloat16
    )
    out, d_out = (padded((rows, heads, head), p) for p in paddings)
    offsets = [
        torch.tensor([0] * n + [0, *sizes], device="cuda").cumsum(0).int()[n:]
        for n, sizes in ((skip, lengths), (0, [16] * len(lengths)))
    ]
    if not near:
        whole = torch.zeros(2**29 + 16, dtype=torch.int32, device="cuda")
        whole[: offsets[0].numel()] = offsets[0]
        offsets[0] = whole[: offsets[0].numel()]
    lse = torch.zeros(heads, rows, device="cuda")
    options = (0.0, head**-0.5, False, False, -1, -1, 0.0, False)
    launches = observer.observe(
        lambda: api.varlen_bwd(
            *(d_out, zeros(rows), zeros(keys), zeros(keys), out, lse),
            *(None, None, None, *offsets, None, longest or max(lengths), 16),
            *options,
        )
    )
    return launches, (out.double() * d_out.double()).sum(-1).transpose(0, 1)


def config_of(kernel):
    fields = ("waves_per_eu", "num_stages", "num_warps")
    return [kernel.metadata._asdict()[field] for field in fields]


def dispatch(args):
    """The error is of the last launch, which is the one whose result AITER uses."""
    api, observer = official_backward(), Observer()
    dense = [(1, 1), (1, 16), (1, 3), (48, 3), (65, 16), (65, 3)]
    packed = [([1], 1, 0), ([1, 1], 3, 0), ([5, 16, 3], 3, 0), ([5, 40, 3], 3, 1)]
    for head in HEADS:
        paddings = [-head % 16, -head % 16 + 8]
        for pair in itertools.product(paddings, repeat=2):
            calls = [(call_dense, sizes, sizes) for sizes in dense]
            calls += [(call_packed, sizes, sizes) for sizes in packed]
            for function, sizes, label in calls:
                launches, reference = function(api, observer, head, pair, *sizes)
                delta = launches[-1][0]["Delta"]
                row = {
                    "sizes": label,
                    "paddings": pair,
                    "max_abs_error": (delta.double() - reference).abs().max().item(),
                    "launches": sorted(
                        {
                            json.dumps([launched_variant(a), config_of(k), digest(k)])
                            for a, k in launches
                        }
                    ),
                }
                print(json.dumps(row), flush=True)


def wrap(args):
    """Rows from element 2^31 on read what lies 2^32 elements before them. `Out` and `DO` are placed in
    larger tensors, so that this is known memory: 2 and 3 where the inputs hold 1. The varlen batch
    has the same rows, as two sequences packed one after the other."""
    import torch

    batch, queries, heads, head = 2, 65600, 128, 128
    shape = (
        (batch * queries, heads, head) if args.packed else (batch, queries, heads, head)
    )
    count = batch * queries * heads * head
    before = 2**31 + 2**20

    def placed(outside):
        whole = torch.full(
            (before + count,), outside, dtype=torch.bfloat16, device="cuda"
        )
        whole[before:] = 1.0
        return whole[before:].view(shape)

    def zeros(rows):
        sizes = (
            (batch * rows, heads, head) if args.packed else (batch, rows, heads, head)
        )
        return torch.zeros(sizes, device="cuda", dtype=torch.bfloat16)

    out, d_out = placed(2.0), placed(3.0)
    inputs = (d_out, zeros(queries), zeros(16), zeros(16), out)
    window = (-1, -1, 0.0, False)
    if args.packed:
        lse = torch.zeros(heads, batch * queries, device="cuda")
        offsets = [
            torch.tensor([0, rows, 2 * rows], device="cuda").int()
            for rows in (queries, 16)
        ]
        call = lambda api: api.varlen_bwd(
            *(*inputs, lse, None, None, None, *offsets, None, queries, 16),
            *(0.0, head**-0.5, False, False, *window),
        )
    else:
        lse = torch.zeros(batch, heads, queries, device="cuda")
        call = lambda api: api.bwd(
            *(*inputs, lse, None, None, None, None, 0.0, head**-0.5, False, *window),
        )
    launches = Observer().observe(lambda: call(official_backward()))
    arguments, kernel = launches[-1]
    # Delta has the queries last, and the rows of a packed batch after the heads.
    axis = lambda size, stride, view: (
        torch.arange(size, device="cuda").view(view) * stride
    )
    if args.packed:
        index = axis(heads, out.stride(1), (-1, 1)) + axis(
            batch * queries, out.stride(0), (1, -1)
        )
    else:
        index = (
            axis(batch, out.stride(0), (-1, 1, 1))
            + axis(heads, out.stride(2), (1, -1, 1))
            + axis(queries, out.stride(1), (1, 1, -1))
        )

    def values(rows):
        found = arguments["Delta"][rows].unique(return_counts=True)
        return {str(value.item()): int(n) for value, n in zip(*found)}

    record = {
        "device": torch.cuda.get_device_name(0),
        "shape": shape,
        "strides": out.stride(),
        "code_object_sha256": digest(kernel),
        "variant": launched_variant(arguments),
        "config": config_of(kernel),
        "expected": float(head),
        "delta_index_below_2^31": values(index < 2**31),
        "delta_index_from_2^31": values(index >= 2**31),
    }
    print(json.dumps(record, indent=1))


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("mode", choices=("table", "exhaustive", "wide", "dispatch", "wrap"))
    parser.add_argument("--target", choices=CONFIGS, required=True)
    parser.add_argument("--aiter", required=True, help="a clean AITER worktree")
    parser.add_argument("--processes", type=int, default=16)
    parser.add_argument("--head", type=int, choices=HEADS, help="wide: one head size")
    parser.add_argument("--packed", action="store_true", help="wrap: a varlen batch")
    args = parser.parse_args()
    sys.path.insert(0, args.aiter)
    globals()[args.mode](args)


if __name__ == "__main__":
    main()
