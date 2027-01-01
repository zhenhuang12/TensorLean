"""Capture a launch of every `_bwd_preprocess` that AITER serves a small call with.

    capture_variants.py --target gfx942 --output DIR [--variant INDEX ...]
    capture_variants.py --check DIR

There is one case for each of the 180 variants with three storages of at most 2^31 - 1 bytes, in the
order of specialise.variants. It calls the unmodified AITER backward once, with an empty autotuning
cache as in a new process. Triton then launches every config that AITER lists for the device, and each
of them is recorded. Delta holds NaN before each config, and is compared with a float64 sum after it.
The launch that follows `_bwd_preprocess` is not made.
"""

import argparse
import functools
import importlib
import json
import sys
from datetime import datetime, timezone
from pathlib import Path
from zipfile import ZipFile

import capture_paths
import specialise
from capture import inspect_kernel, save_kernel

PREFIX = "bwd-preprocess-"
ENTRY = {False: "interface_v2.bwd", True: "interface_v2.varlen_bwd"}
TABLES = (
    Path(__file__).resolve().parents[2]
    / "docs/amdgpu/evidence/bwd-preprocess-variants.zip"
)
# `allConfigs` of BwdPreprocessSelect.lean: PRE_BLOCK, waves_per_eu, num_stages, num_warps.
CONFIGS = {
    "gfx942": [(64, 1, 1, 8), (64, 2, 2, 8), (128, 2, 1, 4), (64, 1, 1, 4)],
    "gfx950": [(64, 2, 2, 8), (64, 2, 1, 8), (64, 2, 2, 4)],
}
BOUND = 1e-5


def served():
    """{index: variant} for the variants of `served` in BwdPreprocessSelect.lean."""
    return {
        index: variant
        for index, variant in enumerate(specialise.variants())
        if all(variant[1:4])
    }


def call_of(variant):
    """The call that selects a variant, and its options."""
    head, _, _, _, *divisible, lengths = variant
    paddings = [-head % 16 + (0 if even else 8) for even in divisible]
    if isinstance(lengths, str):
        queries, heads = {
            "single": (1, 1),
            "oneQuery": (1, 3),
            "general": (65, 3),
            "multiple": (48, 3),
        }[lengths]
        options = {"queries": queries, "heads": heads}
        return specialise.call_dense, {"head": head, "paddings": paddings, **options}
    one_row, one_longest, near = lengths
    rows = [1] if one_row else [1, 1] if one_longest else [5, 16, 3]
    longest = 1 if one_longest else 2 if one_row else 16
    options = {"lengths": rows, "heads": 3, "skip": 0, "longest": longest, "near": near}
    return specialise.call_packed, {"head": head, "paddings": paddings, **options}


class Observer:
    """Record the launches of one call, and the result of each code object."""

    def __init__(self, recorder):
        self.recorder = recorder
        self.launches = {}

    def observe(self, call):
        import torch
        from triton.compiler.compiler import CompiledKernel

        previous = None

        def finish():
            torch.cuda.synchronize()
            self.launches[previous]["delta"] = previous_delta.clone()
            previous_delta.fill_(torch.nan)

        previous_delta = None
        original = CompiledKernel.launch_metadata

        def launch_metadata(kernel, grid, stream, *arguments):
            nonlocal previous, previous_delta
            key = specialise.digest(kernel)
            if previous is not None and key != previous:
                finish()
            if kernel.metadata.name != specialise.KERNEL:
                raise specialise.Launched
            bound = dict(zip(kernel.src.fn.arg_names, arguments, strict=True))
            if previous is None:
                bound["Delta"].fill_(torch.nan)
            previous, previous_delta = key, bound["Delta"]
            self.launches[key] = {
                "variant": specialise.launched_variant(bound),
                "config": [bound["PRE_BLOCK"], *specialise.config_of(kernel)],
                "grid": [int(n) for n in grid],
                "arguments": {n: capture_paths.describe(a) for n, a in bound.items()},
                "group": self.recorder.kernels[kernel.function][1]
                if getattr(kernel, "function", None) in self.recorder.kernels
                else None,
                "kernel": kernel,
            }
            return original(kernel, grid, stream, *arguments)

        self.launches = {}
        CompiledKernel.launch_metadata = launch_metadata
        try:
            call()
        except specialise.Launched:
            pass
        finally:
            CompiledKernel.launch_metadata = original
        if any("delta" not in launch for launch in self.launches.values()):
            raise ValueError("no launch followed _bwd_preprocess")
        return list(self.launches.values())


def capture_case(index, variant, target, output, environment, api, recorder):
    import torch

    torch.manual_seed(capture_paths.SEED)
    backward = importlib.import_module(api.__name__.rsplit(".", 1)[0] + ".bwd")
    getattr(backward, specialise.KERNEL).cache.clear()
    function, options = call_of(variant)
    launches, reference = function(api, Observer(recorder), **options)
    output.mkdir(parents=True)
    records, comparison, failures = [], {}, []
    for launch in launches:
        if launch["variant"] != variant:
            raise ValueError(f"the call selected {launch['variant']}, not {variant}")
        place = CONFIGS[target].index(tuple(launch["config"]))
        group = launch["group"] or recorder.kernels[launch["kernel"].function][1]
        record = save_kernel(group, specialise.KERNEL, target, output)
        fields = {name: launch[name] for name in ("config", "grid", "arguments")}
        records.append(record | fields | {"config_index": place})
        label = f"Delta of config {place}"
        try:
            comparison[label] = capture_paths.compare(
                launch["delta"], reference, BOUND
            )
        except ValueError as error:
            comparison[label] = {"error": str(error)}
            failures.append(label)
    packed = function is specialise.call_packed
    manifest = environment | {
        "utc": datetime.now(timezone.utc).isoformat(),
        "case": output.name,
        "entry": ENTRY[packed],
        "variant_index": index,
        "variant": variant,
        "options": options,
        "seed": capture_paths.SEED,
        "launches": records,
        "reference": "float64 PyTorch on GPU, independent of AITER",
        "comparison": comparison,
        "status": "failed" if failures else "passed",
    }
    (output / "capture.json").write_text(json.dumps(manifest, indent=1) + "\n")
    capture_paths.write_sums(output)
    return manifest


@functools.cache
def compiled_table(target):
    """The digest of each config and variant, compiled without a device."""
    with ZipFile(TABLES) as archive:
        return json.loads(archive.read(f"table-{target}.json"))


def check_directory(directory):
    """Recheck one stored case: digests, selected variant, code objects and results."""
    sys.path.insert(0, str(capture_paths.LINT))
    from isa import InstructionIndex

    capture_paths.check_sums(directory)
    data = json.loads((directory / "capture.json").read_text())
    target, index = data["target"], data["variant_index"]
    variant = served()[index]
    function, options = call_of(variant)
    if (
        data["case"] != f"{PREFIX}{index:04}"
        or data["variant"] != json.loads(json.dumps(variant))
        or data["options"] != json.loads(json.dumps(options))
        or data["entry"] != ENTRY[function is specialise.call_packed]
    ):
        raise ValueError("unexpected case")
    if data["target_id"].split(":")[0] != target:
        raise ValueError("capture target mismatch")
    capture_paths.check_revision(data, {"git-head"})
    isa = InstructionIndex(target)
    places = []
    for launch in data["launches"]:
        place = launch["config_index"]
        places.append(place)
        digest = launch["code_object_sha256"]
        if launch["symbol"] != specialise.KERNEL:
            raise ValueError("unexpected kernel")
        if digest != compiled_table(target)[place][index]:
            raise ValueError("the compiled table has another code object")
        config = json.loads((directory / digest / "kernel.json").read_text())
        listed = CONFIGS[target][place]
        if (
            tuple(launch["config"]) != listed
            or launch["arguments"]["PRE_BLOCK"] != listed[0]
            or tuple(config[k] for k in ("waves_per_eu", "num_stages", "num_warps"))
            != listed[1:]
        ):
            raise ValueError("config mismatch")
        launch["abi"] = inspect_kernel(directory / digest, launch, target, isa)
    if not places or len(set(places)) != len(places):
        raise ValueError("missing or repeated config")
    if set(data["comparison"]) != {f"Delta of config {place}" for place in places}:
        raise ValueError("a launch has no comparison")
    capture_paths.check_comparison(data)
    return data


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--target", choices=CONFIGS)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--variant", action="append", type=int, choices=served())
    parser.add_argument("--check", type=Path, action="append")
    args = parser.parse_args()
    if args.check:
        return capture_paths.report_checks(args.check, check_directory)
    if not args.target or not args.output:
        parser.error("--target and --output are required to capture")
    failed = False
    api, environment = capture_paths.environment_record(args.target)
    recorder = capture_paths.Recorder()
    with recorder.loading():
        for index in args.variant or served():
            name = f"{PREFIX}{index:04}"
            try:
                manifest = capture_case(
                    *(index, served()[index], args.target, args.output / name),
                    *(environment, api, recorder),
                )
                errors = [
                    row.get("max_abs_error", row.get("error"))
                    for row in manifest["comparison"].values()
                ]
                print(manifest["status"], name, errors, flush=True)
                failed |= manifest["status"] != "passed"
            except Exception as error:  # noqa: BLE001  Continue with the other cases.
                failed = True
                print("error", name, type(error).__name__, error, flush=True)
    return failed


if __name__ == "__main__":
    sys.exit(main())
