"""Validate the offline AMD and LLVM reference snapshots, without network access."""

import argparse
import hashlib
import re
from pathlib import Path
from xml.etree import ElementTree
from zipfile import ZipFile

ROOT = Path(__file__).resolve().parents[2] / "docs/amdgpu/isa"
ARCHIVES = {
    "amd-isa.zip": "06e8c92c72332c165a13a5794325a4f79c8fbdd9faf2a6cc42d6d26fc23c0463",
    "llvm-amdgpu.zip": "b832d9f697d0f888f5258ca11aa7dad8372b993ddcaf624d679c3db4717ac760",
}
MANUALS = {
    "amd-instinct-cdna4-instruction-set-architecture.pdf": "c459fb8db759006da52df57b5d7b913686ed7a68b52dc76e3f557f553a5d667f",
    "amd-instinct-mi300-cdna3-instruction-set-architecture.pdf": "0cec4237cd93ce7dd76ee8502771429eb2308ab47dfa389f5bcc34f5903a6e2a",
}


# The first two dwords of a VOP3PX2 instruction hold this constant in bits 16-31,
# CDNA 4 ISA manual, section 7.2.1.
VOP3PX2_PREFIX = 0xD3AC << 16


def number(element):
    return int(element.text, int(element.attrib["Radix"]))


class InstructionIndex:
    """Cross-check LLVM mnemonics, widths and OP fields in the two CDNA captures."""

    def __init__(self, target):
        generation = {"gfx950": 4, "gfx942": 3}[target]
        path = ROOT / "amd-isa.zip"
        if hashlib.sha256(path.read_bytes()).hexdigest() != ARCHIVES[path.name]:
            raise ValueError("AMD ISA archive digest mismatch")
        filename = f"amdgpu_isa_cdna{generation}.xml"
        with ZipFile(path) as archive, archive.open(filename) as stream:
            xml = ElementTree.parse(stream)
        self.instructions = {}
        for instruction in xml.findall("ISA/Instructions/Instruction"):
            for name in instruction.findall(".//InstructionName"):
                self.instructions[name.text] = instruction
        self.formats = {}
        for encoding in xml.findall("ISA/Encodings/Encoding"):
            ranges = encoding.findall(".//Field[FieldName='OP']/BitLayout/Range")
            if len(ranges) != 1:
                continue
            field = ranges[0]
            name = encoding.findtext("EncodingName")
            mask = number(encoding.find("EncodingIdentifierMask"))
            identifiers = {
                number(node)
                for node in encoding.findall("EncodingIdentifiers/EncodingIdentifier")
            }
            if name == "ENC_VOP3PX2":
                # The XML masks bits 16-31 but lists what bits 80-95 hold, the
                # ENCODING and OP of the second half. Check both halves.
                identifiers = {VOP3PX2_PREFIX | value << 64 for value in identifiers}
                mask |= mask << 64
            self.formats[name] = (
                int(encoding.findtext("BitCount")),
                mask,
                identifiers,
                int(field.findtext("BitOffset")),
                (1 << int(field.findtext("BitCount"))) - 1,
            )

    def resolve(self, mnemonic, data, pc):
        name = re.sub(r"_(e32|e64|dpp|sdwa)$", "", mnemonic).upper()
        instruction = self.instructions.get(name)
        if instruction is None:
            raise ValueError(f"{pc:#x}: unknown ISA mnemonic {mnemonic}")
        raw = int.from_bytes(data, "little")
        candidates = set()
        for form in instruction.findall("InstructionEncodings/InstructionEncoding"):
            encoding = form.findtext("EncodingName")
            if encoding not in self.formats:
                continue
            width, mask, identifiers, shift, field_mask = self.formats[encoding]
            opcode = number(form.find("Opcode"))
            if (
                width != 8 * len(data)
                or raw & mask not in identifiers
                or (raw >> shift) & field_mask != opcode
            ):
                continue
            # CDNA 3/4 VOP extensions share their identifier and OP. The low
            # nine SRC0 bits distinguish the XML has_* conditions.
            if encoding.startswith(("VOP1_", "VOP2_", "VOPC_")):
                selector = {249: "has_sdwa", 250: "has_dpp", 255: "has_lit"}
                if form.findtext("EncodingCondition") != selector.get(
                    raw & 511, "default"
                ):
                    continue
            if mnemonic.endswith("_dpp") != encoding.endswith("_DPP"):
                continue
            if mnemonic.endswith("_sdwa") != encoding.endswith("_SDWA"):
                continue
            candidates.add((instruction.findtext("InstructionName"), encoding, opcode))
        if len(candidates) != 1:
            raise ValueError(f"{pc:#x}: missing or ambiguous opcode for {mnemonic}")
        return candidates.pop()


def check_xml(archive, generation, version, count, variants):
    filename = f"amdgpu_isa_cdna{generation}.xml"
    with archive.open(filename) as stream:
        root = ElementTree.parse(stream).getroot()
    if root.findtext("ISA/Architecture/ArchitectureName") != f"AMD CDNA {generation}":
        raise SystemExit(f"{filename}: wrong architecture")
    if root.findtext("Document/SchemaVersion") != version:
        raise SystemExit(f"{filename}: unexpected XML schema")
    formats = {
        node.findtext("EncodingName") for node in root.findall("ISA/Encodings/Encoding")
    }
    names = set()
    total = 0
    for instruction in root.findall("ISA/Instructions/Instruction"):
        name = instruction.findtext("InstructionName")
        encodings = instruction.findall("InstructionEncodings/InstructionEncoding")
        if not name or name in names or not encodings:
            raise SystemExit(
                f"{filename}: missing or duplicate instruction or missing encodings: {name}"
            )
        names.add(name)
        for encoding in encodings:
            if encoding.findtext(
                "EncodingName"
            ) not in formats or not encoding.findtext("Opcode"):
                raise SystemExit(
                    f"{filename}: unresolved encoding or missing opcode for {name}"
                )
        total += len(encodings)
    if len(names) != count or total != variants:
        raise SystemExit(f"{filename}: unexpected inventory {len(names)}/{total}")
    print(
        f"{filename}: schema {version}, {count} instructions, {variants} encoding entries"
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--manuals", type=Path, help="check the two local AMD reference PDFs"
    )
    args = parser.parse_args()
    if args.manuals:
        for filename, digest in MANUALS.items():
            path = args.manuals / filename
            if (
                not path.is_file()
                or hashlib.sha256(path.read_bytes()).hexdigest() != digest
            ):
                raise SystemExit(f"{path}: missing or SHA-256 mismatch")
            print(f"{filename}: 2025-08-05 edition verified")
    for filename, expected in ARCHIVES.items():
        path = ROOT / filename
        if (
            not path.is_file()
            or hashlib.sha256(path.read_bytes()).hexdigest() != expected
        ):
            raise SystemExit(f"{path}: missing or SHA-256 mismatch")
    with ZipFile(ROOT / "amd-isa.zip") as amd:
        check_xml(amd, 4, "1.1.1", 1240, 2568)
        check_xml(amd, 3, "1.1.1", 1150, 2465)
        check_xml(amd, 5, "1.2.0", 1325, 6424)
    with ZipFile(ROOT / "llvm-amdgpu.zip") as llvm:
        usage = llvm.read("docs/AMDGPUUsage.md").decode()
        processors = llvm.read("lib/Target/AMDGPU/GCNProcessors.td").decode()
        for target in ("gfx950", "gfx942", "gfx1250", "gfx1250-strict"):
            if (
                f'"{target}"' not in processors
                or f"EF_AMDGPU_MACH_AMDGCN_{target.upper().replace('-', '_')}"
                not in usage
            ):
                raise SystemExit(
                    f"LLVM: missing processor or ELF identity for {target}"
                )
    print("LLVM: processor and ELF identities present")


if __name__ == "__main__":
    main()
