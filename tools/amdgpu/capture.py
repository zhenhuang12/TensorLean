"""Capture the kernels actually dispatched by the official AITER FA2 interface."""

import hashlib
import importlib
import importlib.metadata
import json
import os
import re
import shutil
import struct
import subprocess
from datetime import datetime, timezone
from pathlib import Path

# ELF e_flags & EF_AMDGPU_MACH, LLVM AMDGPUUsage.
MACH = {"gfx950": 0x4F, "gfx942": 0x4C}
FA2_LAUNCHES = ["attn_fwd", "_bwd_preprocess", "bwd_kernel_fused_noncausal"]
# SHA-256 of the original interface and backward implementation from ROCm/aiter.
SOURCES = {
    "581579ab51ca26ddd4a08a6aa6aa983a78aaf276": (
        "flash_attn_triton_amd",
        "7ff58ecb27d1fcbcc1cd6e1f794bde8e657031672976db79d9d1c1304ca4b783",
        "81fef0488e6e84c51ae993d826bc36cc58dadaa410bb1cc88fe39bf590453aa4",
    ),
    "e7d2453f25e5aaeea72a3a40b284ba453e026624": (
        "flash_attn_triton_amd",
        "173d122e1f06c4e53b51deae7d60ec4c75fa4c879671f4973f0190ab1dd912d4",
        "4a837044d8aadd735da79751371bee983cf1bdf44b1ae4d144dda57755883e97",
    ),
    "bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df": (
        "attention/dao_ai",
        "27e986c7b7c89bb2e70f445ebe5543ead296b60a30c3675e967501e2256b1310",
        "830885355f81828c8dbd0ea52a93c92e743dc0c043cd8084975a2a1622e2b903",
    ),
}


# From ROCm/aiter git/trees/<revision>?recursive=1. Each digest covers the
# sorted "relative path + space + git blob id + newline" list of Python files.
SOURCE_TREES = {
    "581579ab51ca26ddd4a08a6aa6aa983a78aaf276": {
        "attention": "84c49d7c793adf9f3116a3b19c1996e9b1bd9a5c7246ac6c4da23d60a15008c5",
        "utils": "4b5e7d5e7af8fe82025ff6771a9939b621f328a49591fc7a82b26728cb66f344",
    },
    "e7d2453f25e5aaeea72a3a40b284ba453e026624": {
        "attention": "1bd5b3204b6ecd318ac9caaa5fdc4c2b0b76f5437470bc3f120e7262347be6ba",
        "utils": "a527ff17c59ba41d9e5d20d2aa7f24e2a0ba1e66e950b8733cfed99e3eb5e1c7",
    },
    "bd6c17ec21c6e2dfab4ada883bea90c5a0d9c9df": {
        "attention": "1424aa3c49c113440ea6fb10cf0b0f11c37c0feb7e28649c4b1d33222dbd70f9",
        "utils": "e41d9b3d20dd0920d391f05d57d11d831feca49268efe259fceb0f5944192480",
    },
}


def python_tree(folder):
    rows = []
    for path in folder.rglob("*.py"):
        content = path.read_bytes()
        header = f"blob {len(content)}\0".encode()
        blob = hashlib.sha1(header + content, usedforsecurity=False).hexdigest()
        rows.append(f"{path.relative_to(folder).as_posix()} {blob}\n")
    return hashlib.sha256("".join(sorted(rows)).encode()).hexdigest()


def sha256(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def revision_method(root, revision):
    """Verify the installed revision independently of the two Python tree hashes."""
    if (root.parent / ".git").exists():
        git = ["git", "-C", str(root.parent)]
        head = subprocess.check_output([*git, "rev-parse", "HEAD"], text=True).strip()
        if head != revision:
            raise ValueError(f"unexpected AITER checkout {head}, expected {revision}")
        subprocess.run([*git, "diff", "--quiet", "HEAD", "--", root], check=True)
        return "git-head"

    try:
        dist = importlib.metadata.distribution("aiter")
    except importlib.metadata.PackageNotFoundError:
        return "source-match"
    metadata = dist.read_text("direct_url.json")
    if not metadata or dist.locate_file("aiter").resolve() != root:
        return "source-match"
    origin = json.loads(metadata)
    vcs = origin.get("vcs_info", {})
    if vcs.get("vcs") != "git":
        return "source-match"
    url = origin.get("url", "").rstrip("/").removesuffix(".git").lower()
    if url != "https://github.com/rocm/aiter" or vcs.get("commit_id") != revision:
        raise ValueError("AITER installation metadata disagrees with pinned sources")
    return "pep610"


def official_interface():
    import aiter

    root = Path(aiter.__file__).resolve().parent
    kernels = root / "ops/triton/_triton_kernels"
    for revision, (directory, interface_sha, backward_sha) in SOURCES.items():
        folder = kernels / directory
        interface = folder / "interface_v2.py"
        if not interface.is_file() or sha256(interface) != interface_sha:
            continue
        if sha256(folder / "bwd.py") != backward_sha:
            raise ValueError(f"modified AITER backward source in {folder}")
        trees = {
            "attention": python_tree(folder),
            "utils": python_tree(root / "ops/triton/utils"),
        }
        if trees != SOURCE_TREES[revision]:
            raise ValueError(
                f"unrecognized AITER attention or utils source tree for {revision}"
            )
        method = revision_method(root, revision)
        module = ".".join(interface.relative_to(root.parent).with_suffix("").parts)
        api = importlib.import_module(module)
        bwd = importlib.import_module(module.rsplit(".", 1)[0] + ".bwd")
        fwd = importlib.import_module(module.rsplit(".", 1)[0] + ".fwd_prefill")
        if (
            Path(api.__file__).resolve() != interface
            or Path(fwd.__file__).resolve() != folder / "fwd_prefill.py"
            or api.attention_forward_prefill_triton_impl
            is not fwd.attention_forward_prefill_triton_impl
            or Path(bwd.__file__).resolve() != folder / "bwd.py"
            or api.attention_backward_triton_impl
            is not bwd.attention_backward_triton_impl
        ):
            raise ValueError("AITER dispatch does not match the checked source")
        return (
            api,
            revision,
            {"interface_v2.py": interface_sha, "bwd.py": backward_sha},
            trees,
            method,
        )
    raise ValueError(f"no pinned ROCm/aiter FA2 source match in {kernels}")


def check_elf(binary, target):
    if (
        len(binary) < 64
        or binary[:8] != b"\x7fELF\x02\x01\x01\x40"
        or struct.unpack_from("<HH", binary, 16) != (3, 224)
    ):
        raise ValueError("expected a little-endian AMDHSA ELF64 shared code object")
    flags = struct.unpack_from("<I", binary, 48)[0]
    if flags & 0xFF != MACH[target]:
        raise ValueError(f"ELF flags {flags:#x} do not match {target}")
    return flags


def kernel_symbols(binary, name, unsized=False):
    """Resolve the function and descriptor from the actual ELF64 dynamic symbols.

    With unsized, a function symbol without a size, as hand-written assembly
    leaves it, covers the rest of its section.
    """
    table = struct.unpack_from("<Q", binary, 40)[0]
    stride, count = struct.unpack_from("<HH", binary, 58)
    if stride != 64 or table + stride * count > len(binary):
        raise ValueError("invalid ELF section headers")
    sections = list(
        struct.iter_unpack("<IIQQQQIIQQ", binary[table : table + stride * count])
    )
    result = {}
    for section in sections:
        if section[1] != 11:  # SHT_DYNSYM
            continue
        offset, size, link = section[4:7]
        strings = sections[link]
        pool = binary[strings[4] : strings[4] + strings[5]]
        for index, info, _, section_id, address, length in struct.iter_unpack(
            "<IBBHQQ", binary[offset : offset + size]
        ):
            symbol = pool[index : pool.index(0, index)].decode()
            if symbol not in (name, name + ".kd"):
                continue
            flags, base, start, limit = sections[section_id][2:6]
            pos = start + address - base
            if unsized and symbol == name and not length:
                length = start + limit - pos
            if (
                symbol in result
                or not length
                or pos < start
                or pos + length > min(len(binary), start + limit)
            ):
                raise ValueError(f"invalid symbol bounds: {symbol}")
            if symbol == name and (info & 15 != 2 or not flags & 4):
                raise ValueError("kernel must be an executable function")
            result[symbol] = (address, binary[pos : pos + length])
    return result[name], result[name + ".kd"]


def note_text(text):
    notes = re.findall(
        r"AMDGPU Metadata:\s*---\s*\n(.*?)^\.\.\.", text, re.MULTILINE | re.DOTALL
    )
    if len(notes) != 1:
        raise ValueError("expected a single AMDGPU metadata note")
    return notes[0]


def embedded_metadata(binary):
    llvm = Path(os.getenv("ROCM_PATH", "/opt/rocm")) / "llvm/bin/llvm-readobj"
    tool = llvm if llvm.is_file() else shutil.which("llvm-readobj")
    if not tool:
        raise ValueError("llvm-readobj is required to verify the HSACO metadata")
    result = subprocess.run(
        [tool, "--notes", "-"], input=binary, capture_output=True, check=True
    )
    return note_text(result.stdout.decode())


def instruction_inventory(disassembly, symbol, pc, text, isa):
    """Match the disassembly with every code byte and count the instructions."""
    words = bytearray()
    inventory = {}
    for line in disassembly.splitlines():
        match = re.search(r"// ([0-9A-Fa-f]+): ((?:[0-9A-Fa-f]{8}\b\s*)+)", line)
        if not match:
            continue
        address = int(match[1], 16)
        if pc <= address < pc + len(text):
            if address != pc + len(words):
                raise ValueError("non-contiguous instruction addresses")
            encoded = b"".join(
                int(word, 16).to_bytes(4, "little") for word in match[2].split()
            )
            if text[len(words) : len(words) + len(encoded)] != encoded:
                raise ValueError(
                    f"disassembly bytes differ from {symbol} at {address:#x}"
                )
            words.extend(encoded)
            mnemonic = line.split()[0]
            name, encoding, opcode = isa.resolve(mnemonic, encoded, address)
            record = inventory.setdefault(
                (mnemonic, encoding, opcode),
                {
                    "mnemonic": mnemonic,
                    "xml_name": name,
                    "encoding": encoding,
                    "opcode": opcode,
                    "first_pc": address,
                    "count": 0,
                },
            )
            record["count"] += 1
    if words != text:
        raise ValueError(f"disassembly bytes differ from {symbol} in HSACO")
    return list(inventory.values())


def inspect_kernel(folder, row, target, isa):
    """Check the descriptor, kernarg size and disassembly against the ELF payload."""
    symbol = row["symbol"]
    binary = (folder / "kernel.hsaco").read_bytes()
    if hashlib.sha256(binary).hexdigest() != row["code_object_sha256"]:
        raise ValueError("HSACO digest mismatch")
    if check_elf(binary, target) != row["elf_flags"]:
        raise ValueError("ELF flags mismatch")
    (pc, text), (descriptor_pc, descriptor) = kernel_symbols(binary, symbol)
    if len(descriptor) != 64:
        raise ValueError("expected a 64-byte kernel descriptor")
    # LLVM AMDGPUUsage, kernel descriptor bit 458. On GFX9 this is
    # reserved, not a selector for a second supported wave size.
    properties = struct.unpack_from("<H", descriptor, 56)[0]
    if properties & (1 << 10):
        raise ValueError("reserved GFX9 wave32 descriptor bit is set")
    kernarg, delta = struct.unpack_from("<I4xq", descriptor, 8)
    if descriptor_pc % 64 or pc % 256 or descriptor_pc + delta != pc:
        raise ValueError("descriptor entry point mismatch")
    metadata = note_text((folder / "metadata.txt").read_text())
    embedded = embedded_metadata(binary)
    waves = re.findall(r"^\s*\.wavefront_size:\s+(\d+)\s*$", embedded, re.MULTILINE)
    if len(waves) != 1 or int(waves[0]) != 64:
        raise ValueError("expected one GFX9 wave64 metadata entry")
    wavefront_size = int(waves[0])
    for field, value in {
        ".name": symbol,
        ".symbol": symbol + ".kd",
        ".kernarg_segment_size": kernarg,
        ".wavefront_size": wavefront_size,
        "amdhsa.target": "amdgcn-amd-amdhsa--" + target,
    }.items():
        if not re.search(
            rf"^\s*{re.escape(field)}:\s+{re.escape(str(value))}\s*$",
            metadata,
            re.MULTILINE,
        ):
            raise ValueError(f"unexpected AMDHSA metadata: {field}")
    config = json.loads((folder / "kernel.json").read_text())
    if config["name"] != symbol or config["target"] != {
        "arch": target,
        "backend": "hip",
        "warp_size": wavefront_size,
    }:
        raise ValueError("Triton kernel name or target mismatch")
    launch_config = {}
    for key in ("num_warps", "num_ctas", "num_stages"):
        value = config.get(key)
        if type(value) is not int or value <= 0:
            raise ValueError(f"invalid Triton {key} for {symbol}")
        launch_config[key] = value
    disassembly = (folder / "disassembly.txt").read_text()
    if f"<{symbol}>:" not in disassembly or "<unknown>" in disassembly:
        raise ValueError(f"incomplete disassembly for {symbol}")
    inventory = instruction_inventory(disassembly, symbol, pc, text, isa)
    args = [
        (int(offset), int(size))
        for offset, size in re.findall(r"\.offset:\s+(\d+)\s+\.size:\s+(\d+)", metadata)
    ]
    if not args or len(args) != metadata.count(".value_kind:"):
        raise ValueError("incomplete kernarg metadata")
    end = 0
    for offset, size in args:
        if offset < end or not size or offset + size > kernarg:
            raise ValueError("overlapping or out-of-bounds kernarg")
        end = offset + size
    if metadata != embedded:
        raise ValueError("metadata differs from embedded HSACO note")
    return {
        "launch_config": launch_config,
        "wavefront_size": wavefront_size,
        "entry_pc": pc,
        "code_bytes": len(text),
        "kernarg_bytes": kernarg,
        "descriptor_pc": descriptor_pc,
        "entry_offset": delta,
        "args": args,
        "instructions": inventory,
    }


def save_kernel(group, symbol, target, output):
    paths = {Path(key).suffix: Path(value) for key, value in group.items()}
    binary = paths[".hsaco"].read_bytes()
    flags = check_elf(binary, target)
    digest = hashlib.sha256(binary).hexdigest()
    directory = output / digest
    if not directory.exists():
        directory.mkdir()
        # Gluon kernels start from TTGIR and have no TTIR.
        ir = ".ttir" if ".ttir" in paths else ".ttgir"
        for suffix in (".hsaco", ".amdgcn", ".json", ir):
            shutil.copyfile(paths[suffix], directory / ("kernel" + suffix))
        llvm = Path(os.getenv("ROCM_PATH", "/opt/rocm")) / "llvm/bin"
        for command, name in [
            ([llvm / "llvm-objdump", "-d", f"--mcpu={target}"], "disassembly.txt"),
            (
                [llvm / "llvm-readobj", "--file-headers", "--notes", "--symbols"],
                "metadata.txt",
            ),
        ]:
            with (directory / name).open("w") as stream:
                subprocess.run(
                    [*command, directory / "kernel.hsaco"], stdout=stream, check=True
                )
    assembly = (directory / "disassembly.txt").read_text()
    if f"<{symbol}>:" not in assembly or "<unknown>" in assembly:
        raise ValueError(f"incomplete disassembly for {symbol}")
    if sha256(directory / "kernel.hsaco") != digest:
        raise ValueError("code object changed during capture")
    return {"symbol": symbol, "code_object_sha256": digest, "elf_flags": flags}


def capture(target, output):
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
    try:
        package_version = importlib.metadata.version("aiter")
    except importlib.metadata.PackageNotFoundError:
        package_version = None
    runtime = triton.knobs.runtime
    kernels = {}
    launches = []

    def loaded(module, function, name, group, key):
        kernels[function] = (name, group)

    def launched(metadata):
        event = metadata.get()
        name, group = kernels[event["function"]]
        if name != event["name"]:
            raise ValueError("launch symbol differs from loaded kernel")
        launches.append((name, group))

    shape = (1, 128, 2, 128)
    seed = 913
    torch.manual_seed(seed)
    q, k, v, dout = [
        torch.randn(shape, device="cuda", dtype=torch.bfloat16) for _ in range(4)
    ]
    options = (None, 0.0, shape[-1] ** -0.5, False, -1, -1, 0.0, False)

    def invoke():
        out, lse, _, _ = api.fwd(q, k, v, None, *options)
        _, _, _, delta = api.bwd(dout, q, k, v, out, lse, None, None, None, *options)
        torch.cuda.synchronize()
        return out, delta

    runtime.kernel_load_end_hook.add(loaded)
    try:
        # Autotuning may execute many candidate kernels. Record the subsequent call.
        invoke()
        runtime.launch_enter_hook.add(launched)
        try:
            out, delta = invoke()
        finally:
            runtime.launch_enter_hook.remove(launched)
    finally:
        runtime.kernel_load_end_hook.remove(loaded)
    if [name for name, _ in launches] != FA2_LAUNCHES:
        raise ValueError(f"unexpected FA2 dispatch: {[name for name, _ in launches]}")
    reference = (out.float() * dout.float()).sum(-1).transpose(1, 2)
    observed = delta[..., : shape[1]]
    torch.testing.assert_close(observed, reference, rtol=1e-5, atol=1e-5)
    records = [save_kernel(group, name, target, output) for name, group in launches]
    return {
        "utc": datetime.now(timezone.utc).isoformat(),
        "target": target,
        "device": device.name,
        "target_id": device.gcnArchName,
        "torch": torch.__version__,
        "triton": triton.__version__,
        "hip": torch.version.hip,
        "repository": "ROCm/aiter",
        "revision": revision,
        "revision_method": method,
        "verified_revision": revision if method != "source-match" else None,
        "source_sha256": hashes,
        "source_trees": trees,
        "aiter_version": package_version,
        "entry": api.__name__,
        "backend": "triton",
        "launches": records,
        "shape_bshd": shape,
        "dtype": "bf16",
        "seed": seed,
        "check": "FA2 Delta only",
        "rtol": 1e-5,
        "atol": 1e-5,
        "max_abs_error": (observed - reference).abs().max().item(),
    }
