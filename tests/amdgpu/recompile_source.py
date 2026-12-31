"""Compile the unmodified AITER sources of the FA2 captures again and compare every stage.

No GPU is needed. AITER's own interface is called with the shapes of the capture, and Triton compiles
each kernel that it asks for, for every autotuning config. Nothing is launched. For each captured
kernel, a config with the settings in kernel.json must give the recorded TTIR byte for byte. The report
says whether the assembly and the loaded sections of the code object are the recorded ones as well.
`source-binding.json` holds the digests, and which of these comparisons hold.

    recompile_source.py --target gfx950 --aiter <checkout or archive> --triton <unpacked wheel>

The wheel is Triton 3.8.0 from PyPI, whose digests are in `source-binding.json`. The captures were
compiled with the 3.8.0 of their images, which has another build of LLVM.

    curl -LO <url>; python3 -m zipfile -e <wheel> <directory>

Triton writes the paths of source files into debug information. The files are read where they are, and
the paths of the capture are what is written. Nothing else is changed.
"""

import argparse
import hashlib
import importlib.util
import json
import os
import sys
import tempfile
import types
from pathlib import Path
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "tools/amdgpu"))
EVIDENCE = ROOT / "docs/amdgpu/evidence"
BINDING = EVIDENCE / "source-binding.json"

STAGES = {"ttir": "kernel.ttir", "amdgcn": "kernel.amdgcn", "hsaco": "kernel.hsaco"}
# What the loader maps and a launch uses: code, descriptor and metadata.
LOADED = (".text", ".rodata", ".note")
COMPUTE_UNITS = {"gfx942": 304, "gfx950": 256}
# The part of kernel.json that a config of the autotuner sets.
CONFIG = ("num_warps", "waves_per_eu", "num_stages")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def as_bytes(stage):
    return stage if isinstance(stage, bytes) else stage.encode()


def sections(binary):
    """Contents of the loaded sections by name."""
    table, count, names = (
        int.from_bytes(binary[start:stop], "little")
        for start, stop in ((40, 48), (60, 62), (62, 64))
    )

    def field(index, start, size):
        offset = table + 64 * index + start
        return int.from_bytes(binary[offset : offset + size], "little")

    found = {}
    for index in range(count):
        start = field(names, 24, 8) + field(index, 0, 4)
        name = binary[start : binary.index(0, start)].decode()
        if name in LOADED:
            offset, size = field(index, 24, 8), field(index, 32, 8)
            found[name] = binary[offset : offset + size]
    return found


def same_stages(kernel, folder):
    """Which stages of a compilation are the recorded ones."""
    recorded = {stage: (folder / name).read_bytes() for stage, name in STAGES.items()}
    code = sections(recorded["hsaco"])
    return {
        "ttir": as_bytes(kernel.asm["ttir"]) == recorded["ttir"],
        "amdgcn": as_bytes(kernel.asm["amdgcn"]) == recorded["amdgcn"],
        "loaded": [
            name
            for name, contents in sections(kernel.asm["hsaco"]).items()
            if contents == code[name]
        ],
        "hsaco": kernel.asm["hsaco"] == recorded["hsaco"],
    }


def relocate(prefixes):
    """Let Triton name its own files and those of AITER by the paths of the capture."""
    from triton.runtime.jit import JITCallable

    def named(function):
        path = vars(function)["file_name"]
        for here, there in prefixes.items():
            if path.startswith(here):
                return there + path[len(here) :]
        raise ValueError(f"{path}: neither AITER nor Triton")

    def record(function, path):
        vars(function)["file_name"] = path

    JITCallable.file_name = property(named, record)


def compile_sources(target, aiter, triton_root, prefixes):
    """Name and compiled kernel of every compilation that the interface asks for."""
    sys.path[:0] = [str(triton_root), str(aiter)]
    os.environ["AITER_TRITON_ONLY"] = "1"
    import torch
    from specialise import PACKAGE, AbsentDevice
    from triton.runtime import autotuner, driver, jit

    class Device(AbsentDevice):
        def get_current_stream(self, _):
            return 0

    # The tensors are on the CPU, whose device has no index.
    torch.Tensor.is_cuda = property(lambda _: True)
    torch.cuda.current_device = lambda: None
    torch.cuda.get_device_properties = lambda *_: types.SimpleNamespace(
        multi_processor_count=COMPUTE_UNITS[target]
    )
    driver.set_active(Device(target))
    # Importing the package itself would build its native extension.
    spec = importlib.util.find_spec("aiter")
    package = types.ModuleType("aiter")
    package.__path__, package.__spec__ = list(spec.submodule_search_locations), spec
    sys.modules["aiter"] = package
    api = importlib.import_module(PACKAGE + "interface_v2")
    relocate(prefixes)

    compiled = []
    compile_only = jit.JITFunction.run

    def run(function, *arguments, grid, warmup, **options):
        kernel = compile_only(function, *arguments, grid=grid, warmup=True, **options)
        compiled.append((function.__name__, kernel))

    def every_config(tuner, *arguments, **options):
        for config in tuner.configs:
            tuner.fn.run(*arguments, **options, **config.all_kwargs())

    jit.JITFunction.run = run
    autotuner.Autotuner.run = every_config

    # The call of `capture` in tools/amdgpu/capture.py.
    shape = (1, 128, 2, 128)
    q, k, v, dout = [torch.ones(shape, dtype=torch.bfloat16) for _ in range(4)]
    options = (None, 0.0, shape[-1] ** -0.5, False, -1, -1, 0.0, False)
    out, lse, _, _ = api.fwd(q, k, v, None, *options)
    api.bwd(dout, q, k, v, out, lse, None, None, None, *options)
    return compiled


def compare(target, aiter, triton_root):
    import verify

    binding = json.loads(BINDING.read_text())
    pins = binding["targets"][target]
    library = triton_root / "triton/_C" / binding["triton"]["library"]
    if verify.sha256(library) != binding["triton"]["library_sha256"]:
        raise ValueError(f"{library}: another compiler")
    with tempfile.TemporaryDirectory(prefix="tensorlean-rebuild-", dir="/tmp") as temp:
        temp = Path(temp)
        os.environ["TRITON_CACHE_DIR"] = str(temp / "cache")
        capture = temp / "capture"
        with ZipFile(EVIDENCE / pins["archive"]) as archive:
            archive.extractall(capture)
        data = json.loads((capture / "capture.json").read_text())
        source = verify.check_source(capture, data, aiter)
        prefixes = {
            f"{triton_root}/": binding["paths"]["triton"],
            f"{aiter}/": binding["paths"]["aiter"],
        }
        compiled = compile_sources(target, aiter, triton_root, prefixes)
        result = {}
        for row in data["launches"]:
            symbol = row["symbol"]
            folder = capture / row["code_object_sha256"]
            recorded = json.loads((folder / "kernel.json").read_text())
            config = {key: recorded[key] for key in CONFIG}
            wanted = {
                s: digest((folder / name).read_bytes()) for s, name in STAGES.items()
            }
            if wanted != pins["kernels"][symbol]["sha256"]:
                raise ValueError(f"{symbol}: the capture differs from the binding")
            candidates = [
                same_stages(kernel, folder)
                for name, kernel in compiled
                if name == symbol
                and {key: getattr(kernel.metadata, key) for key in CONFIG} == config
            ]
            candidates = [same for same in candidates if same["ttir"]]
            if not candidates:
                raise ValueError(f"{symbol}: no compilation gives the captured TTIR")
            result[symbol] = candidates[0]
            if result[symbol] != pins["kernels"][symbol]["rebuilt"]:
                raise ValueError(f"{symbol}: {result[symbol]} differs from the record")
    return {"target": target, "source": source, "rebuilt": result}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", required=True, choices=COMPUTE_UNITS)
    parser.add_argument("--aiter", required=True, type=Path)
    parser.add_argument("--triton", required=True, type=Path)
    args = parser.parse_args()
    report = compare(args.target, args.aiter.resolve(), args.triton.resolve())
    json.dump(report, sys.stdout, indent=2)
    print()


if __name__ == "__main__":
    main()
