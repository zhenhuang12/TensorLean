"""Capture official AMD kernels that are launched outside Triton.

These are the assembly attention kernels and the HIP kernels of AITER, and the
Composable Kernel (CK) backend of FlashAttention. Each case runs in its own
process, so that the HIP runtime writes its code objects and its launch log to a
fresh directory. The kernels and their hosts stay unmodified.

The cases that enter through flash_attn need the CK build of the pinned FlashAttention in the environment.
They run only when named with --case.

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


def ck_deterministic_backward():
    """The deterministic varlen backward clears its accumulator on the device."""

    lengths_q, lengths_k = [1, 130, 64], [77, 256, 3]
    offsets, ranges = capture_paths.split_sequences(lengths_q, lengths_k)
    q, dout = [random_bf16(sum(lengths_q), 2, 128) for _ in range(2)]
    k, v = [random_bf16(sum(lengths_k), 2, 128) for _ in range(2)]
    inputs = [x.requires_grad_() for x in (q, k, v)]
    out = importlib.import_module("flash_attn").flash_attn_varlen_func(
        *(*inputs, *offsets, max(lengths_q), max(lengths_k)), deterministic=True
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


CK_DECODE = ["ck_tile::FmhaFwdSplitKVKernel<", "ck_tile::FmhaFwdSplitKVCombineKernel<"]
CK_ENTRY = "flash_attn.flash_attn_with_kvcache"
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
        ["ck_tile::GroupedFlatmmKernel<"],
        "aiter.ops.deepgemm.deepgemm",
    ),
    "ck-deepgemm-fp8": (
        masked_grouped_gemm,
        {"fp8": True},
        ["ck_tile::GroupedFlatmmKernel<"],
        "aiter.ops.deepgemm.deepgemm",
    ),
    "ck-varlen-bwd-deterministic": (
        ck_deterministic_backward,
        {},
        [
            "ck_tile::FmhaFwdKernel<",
            "ck_tile::FmhaBwdOGradDotOKernel<",
            "::DqAccPrezeroKernel",
            "ck_tile::FmhaBwdDQDKDVKernel<",
            "ck_tile::FmhaBwdConvertQGradKernel<",
        ],
        "flash_attn.flash_attn_varlen_func",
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
}


# Launch log of the HIP runtime.


def is_official(name):
    # CK kernel names start with a templated return type.
    return "aiter::" in name or "ck_tile::" in name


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
    HIP runtime agrees with one or the other. Both spellings are listed.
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
    return {
        name: symbol
        for names in spellings
        for name, symbol in zip(names.splitlines(), symbols, strict=True)
    }


def find_objects(names, dump):
    """The dumped code object that holds each launched kernel."""
    found = {}
    for path in sorted(dump.glob("_code_object*.o")):
        for name, symbol in object_symbols(path).items():
            if name not in names:
                continue
            if name in found and sha256(found[name][0]) != sha256(path):
                raise ValueError(f"two code objects hold {name}")
            found[name] = (path, symbol)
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
        "assembly_objects": str(root / "hsa"),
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
    environment.pop("triton")
    if entry.startswith("flash_attn."):
        for field in ("source_sha256", "source_trees"):
            environment.pop(field)
        environment["repository"] = "Dao-AILab/flash-attention"
        environment["revision"] = FLASH_ATTENTION
        environment["revision_method"] = "git-head"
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
        command = [sys.executable, str(Path(__file__).resolve()), "--run", name]
        command += ["--target", target, "--output", str(result_path)]
        subprocess.run(command, cwd=dump, env=environment, check=True)
        manifest = json.loads(result_path.read_text())

        # Compiler processes started by the build may leave logs of their own.
        logs = [p.read_text(errors="replace") for p in dump.glob("hip.log*")]
        marked = [log for log in logs if "hipMemGetInfo" in log]
        if len(marked) != 1:
            raise ValueError(f"expected one marked launch log, found {len(marked)}")
        launches = parse_launches(recorded_log(marked[0]))
        names = [launch["name"] for launch in launches]
        if not dispatch_matches(names, CASES[name][2]):
            raise ValueError(f"unexpected dispatch: {names}")

        output.mkdir(parents=True)
        objects = find_objects(names, dump)
        assembly = Path(manifest.pop("assembly_objects"))
        committed = {
            sha256(p): str(p.relative_to(assembly)) for p in assembly.rglob("*.co")
        }
        manifest["launches"] = []
        for launch in launches:
            record = save_object(*objects[launch["name"]], target, output)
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
    if data["revision_method"] != "git-head":
        raise ValueError("AITER revision is not verified")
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
    default = [name for name in CASES if not CASES[name][3].startswith("flash_attn.")]
    for name in args.case or default:
        try:
            failed |= capture_case(name, args.target, args.output / name)
        except (OSError, ValueError, subprocess.CalledProcessError) as error:
            failed = True
            print("error", name, error, flush=True)
    return failed


if __name__ == "__main__":
    sys.exit(main())
