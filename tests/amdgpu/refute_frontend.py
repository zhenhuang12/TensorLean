"""Change one step of the AMDGPU front end at a time and prove that a statement about it is then false.

A failed proof script says nothing about its statement, so each mutant comes with a refutation: Lean proves the
negation of an expected statement from a given file or value. The specifications must still compile. The same
refutation must fail with the unchanged reader. Only the modules that depend on the change are compiled again.

    refute_frontend.py --scratch /tmp/refute --jobs 24 [name ...]

Build the front end first. `RefuteFrontend.lean` has the files and lemmas that the refutations use.
"""

import argparse
import os
import re
import shutil
import subprocess
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
LEAN = ROOT / "lean"
BUILT = LEAN / ".lake/build/lib/lean"
PRELUDE = ROOT / "tests/amdgpu/RefuteFrontend.lean"
IMPORT = re.compile(r"^import (AMDGPU\S+)", re.MULTILINE)

HEADER = "header (id := bothModes) (file := F.patch {} {} {}) (by decide +kernel) (by decide +kernel)"
FLAGS = "flags (id := {}) (file := F.patch 48 4 {}) (by decide +kernel) (by unfold TargetIs; decide +kernel)"
SECTION = "fun holds => by have := ((holds (sectionOf {} {} {} {})).1 (by decide +kernel)).1; wrong_form this"
SEGMENT = "segments (file := F.patch {} {} {}) (by decide +kernel) (by decide +kernel)"
FORM = (
    "form (file := bytesOf [1, 0, 0, 0, 0, 0, 0, 0, 0]) (offset := 0) (kind := {}) (number := {}) "
    "(next := {}) (by decide +kernel) (by decide)"
)
TABLE = (
    "table (file := F.patch (lines + {0}) {1} {2}) (s := lineSection (F.patch (lines + {0}) {1} {2})) "
    "(by decide +kernel) (by decide +kernel)"
)
UNIT = (
    "unit (file := F.patch (info + {0}) {1} {2}) "
    "(sections := value (F.patch (info + {0}) {1} {2}).sections) (files := (List.range 8).map toString) "
    "(by decide +kernel) (by decide +kernel)"
)
RUN = (
    "fun holds => {} (holds (bytesOf {}) lineHeader {} 9 0 {{}} {} (by decide +kernel)) "
    "(by decide) rfl (by decide +kernel) (by decide +kernel) (by decide +kernel)"
)
FORMS_END = '(".strtab", 3, [0])]'

IN_MODE = "fun holds => absurd (holds 8 {} {}) (by decide +kernel)"
SETREG = "fun holds => absurd ((holds .gfx950 {} 0 [] {} (by decide)).1 (by decide +kernel)).2.2.1 (by decide)"


def drop(text):
    return [("Elf", text, "")]


def section_form(name, kind, flags):
    return (
        [("Elf", FORMS_END, f'(".strtab", 3, [0]), ("{name}", {kind}, [{flags}])]')],
        "SectionCheckExpected",
        SECTION.format(f'"{name}"', kind, flags, 0x1000),
    )


# name: (changes as (module, text, replacement), proposition, proof of its negation)
MUTANTS = {
    # the header
    "magic": (
        [
            (
                "Elf",
                'file.expect 0 4 0x464c457f "ELF magic"',
                'file.expect 0 3 0x4c457f "ELF magic"',
            )
        ],
        "HeaderExpected",
        HEADER.format(3, 1, 0),
    ),
    "class": (
        drop('  file.expect 4 1 2 "ELF class"\n'),
        "HeaderExpected",
        HEADER.format(4, 1, 1),
    ),
    "byte-order": (
        drop('  file.expect 5 1 1 "byte order"\n'),
        "HeaderExpected",
        HEADER.format(5, 1, 2),
    ),
    "elf-version": (
        drop('  file.expect 6 1 1 "ELF version"\n'),
        "HeaderExpected",
        HEADER.format(6, 1, 0),
    ),
    "os-abi": (
        drop('  file.expect 7 1 64 "OS ABI"\n'),
        "HeaderExpected",
        HEADER.format(7, 1, 65),
    ),
    "abi-1": (
        [
            (
                "Elf",
                "version == 3 || version == 4",
                "version == 1 || version == 3 || version == 4",
            )
        ],
        "HeaderExpected",
        HEADER.format(8, 1, 1),
    ),
    "abi-2": (
        [
            (
                "Elf",
                "version == 3 || version == 4",
                "version == 2 || version == 3 || version == 4",
            )
        ],
        "HeaderExpected",
        HEADER.format(8, 1, 2),
    ),
    "abi-5": (
        [
            (
                "Elf",
                "version == 3 || version == 4",
                "version == 3 || version == 4 || version == 5",
            )
        ],
        "HeaderExpected",
        HEADER.format(8, 1, 5),
    ),
    "type": (
        drop('  file.expect 16 2 3 "e_type"\n'),
        "HeaderExpected",
        HEADER.format(16, 2, 2),
    ),
    "machine": (
        drop('  file.expect 18 2 224 "e_machine"\n'),
        "HeaderExpected",
        HEADER.format(18, 2, 190),
    ),
    "version": (
        drop('  file.expect 20 4 1 "e_version"\n'),
        "HeaderExpected",
        HEADER.format(20, 4, 2),
    ),
    "entry": (
        drop('  file.expect 24 8 0 "e_entry"\n'),
        "HeaderExpected",
        HEADER.format(24, 8, 4096),
    ),
    "ehsize": (
        drop('  file.expect 52 2 64 "e_ehsize"\n'),
        "HeaderExpected",
        HEADER.format(52, 2, 52),
    ),
    "phentsize": (
        drop('  file.expect 54 2 56 "e_phentsize"\n'),
        "HeaderExpected",
        HEADER.format(54, 2, 32),
    ),
    "shentsize": (
        drop('  file.expect 58 2 64 "e_shentsize"\n'),
        "HeaderExpected",
        HEADER.format(58, 2, 40),
    ),
    "flags-upper": (
        [("Elf", "targetOf (← file.read 48 4)", "targetOf (← file.read 48 2)")],
        "HeaderExpected",
        FLAGS.format("bothModes", "0x1054f"),
    ),
    "flags-unknown": (
        drop(
            '  require (flags < 2 ^ 12) s!"byte 48: unknown bits in e_flags {flags}"\n'
        ),
        "HeaderExpected",
        FLAGS.format("bothModes", "0x154f"),
    ),
    "sramecc-0": (
        [
            (
                "Elf",
                'featureMode "sramecc" (flags / 2 ^ 10 % 4)',
                'featureMode "sramecc" (max 1 (flags / 2 ^ 10 % 4))',
            )
        ],
        "HeaderExpected",
        FLAGS.format("bothModes", "0x14f"),
    ),
    "xnack-0": (
        [
            (
                "Elf",
                'featureMode "xnack" (flags / 2 ^ 8 % 4)',
                'featureMode "xnack" (max 1 (flags / 2 ^ 8 % 4))',
            )
        ],
        "HeaderExpected",
        FLAGS.format("bothModes", "0x44f"),
    ),
    "processor": (
        [("Elf", "| 0x4c => .ok Target.gfx942", "| 0x4c | 0x4b => .ok Target.gfx942")],
        "HeaderExpected",
        FLAGS.format("⟨.gfx942, none, none⟩", "0x54b"),
    ),
    "processor-950": (
        [("Elf", "| 0x4f => .ok Target.gfx950", "| 0x4f | 0x50 => .ok Target.gfx950")],
        "HeaderExpected",
        FLAGS.format("bothModes", "0x550"),
    ),
    # slices
    "slice-empty": (
        [
            (
                "CodeObject",
                "  return { size := count, bits := ← file.read offset count }",
                '  if count = 0 then .error "empty slice" else return { size := count, bits := ← file.read offset count }',
            )
        ],
        "SliceExpected",
        (
            "fun holds => absurd ((holds ⟨1, 7⟩ ⟨0, 0⟩ 0 0).2 ⟨by decide, rfl, by decide, by simp [File.field, "
            "Nat.mod_one]⟩) (by decide)"
        ),
    ),
    "slice-size": (
        [
            (
                "CodeObject",
                "  return { size := count, bits := ← file.read offset count }",
                "  return { size := count + 1, bits := ← file.read offset count }",
            )
        ],
        "SliceExpected",
        "fun holds => absurd ((holds ⟨1, 7⟩ ⟨2, 7⟩ 0 1).1 (by decide)).2.1 (by decide)",
    ),
    "slice-end": (
        [
            (
                "CodeObject",
                "if offset + count ≤ file.size then",
                "if offset ≤ file.size then",
            )
        ],
        "SliceExpected",
        "fun holds => absurd ((holds ⟨1, 7⟩ ⟨2, 7⟩ 0 2).1 (by decide)).1 (by decide)",
    ),
    # sections
    "section-rela": section_form(".rela.dyn", 4, 2),
    "section-got": section_form(".got", 1, 3),
    "section-tbss": section_form(".tbss", 8, 0x403),
    "section-init": section_form(".init_array", 14, 3),
    "section-data": section_form(".data", 1, 3),
    "section-text-writable": (
        [("Elf", '(".text", 1, [6])', '(".text", 1, [6, 7])')],
        "SectionCheckExpected",
        SECTION.format('".text"', 1, 7, 0x1000),
    ),
    "section-rodata-flags": (
        [("Elf", '(".rodata", 1, [2, 0x32])', '(".rodata", 1, [2, 0x32, 0x12])')],
        "SectionCheckExpected",
        SECTION.format('".rodata"', 1, 0x12, 0x1000),
    ),
    "section-type": (
        [("Elf", "s.kind == kind && flags.contains s.flags", "flags.contains s.flags")],
        "SectionCheckExpected",
        SECTION.format('".bss"', 1, 3, 0x1000),
    ),
    "section-debug-flags": (
        [
            (
                "Elf",
                "then some (1, [0, 0x30]) else",
                "then some (1, [0, 0x30, 0x800]) else",
            )
        ],
        "SectionCheckExpected",
        SECTION.format('".debug_line"', 1, 0x800, 0),
    ),
    "section-zdebug": (
        [
            (
                "Elf",
                'if ".debug_".toList.isPrefixOf name.toList then',
                'if ".debug_".toList.isPrefixOf name.toList || ".zdebug_".toList.isPrefixOf name.toList then',
            )
        ],
        "SectionCheckExpected",
        SECTION.format('".zdebug_line"', 1, 0, 0),
    ),
    "section-debug-prefix": (
        [("Elf", 'if ".debug_".toList.isPrefixOf', 'if ".debug".toList.isPrefixOf')],
        "SectionCheckExpected",
        SECTION.format('".debugger"', 1, 0, 0),
    ),
    "section-address": (
        [("Elf", "require (s.isLoaded || s.address == 0)", "require true")],
        "SectionCheckExpected",
        'fun holds => absurd ((holds (sectionOf ".comment" 1 0x30 1)).1 (by decide +kernel)).2 (by decide)',
    ),
    "section-end": (
        [
            (
                "Elf",
                "require (result.isZero || result.offset + result.size ≤ file.size)",
                "require true",
            )
        ],
        "SectionFormsExpected",
        "sections (file := F.patch (0x1728 + 64 * 18 + 32) 8 100000) (by decide +kernel) (by decide +kernel)",
    ),
    "name-ascii": (
        [
            (
                "Elf",
                '      require (byte < 128) s!"byte {offset}: not an ASCII name"\n',
                "",
            )
        ],
        "SectionFormsExpected",
        (
            "sections (file := F.patch (F.field (0x1728 + 64 * 20 + 24) 8 + F.field (0x1728 + 64 * 12) 4 + 7) 1 200) "
            "(by decide +kernel) (by decide +kernel)"
        ),
    ),
    # segments. Header 2 maps the code
    "segment-tls": (
        [("Elf", "(0x6474e552, [4])]", "(0x6474e552, [4]), (7, [4])]")],
        "SegmentFormsExpected",
        SEGMENT.format("(64 + 56 * 7)", 4, 7),
    ),
    "segment-interp": (
        [("Elf", "(0x6474e552, [4])]", "(0x6474e552, [4]), (3, [4])]")],
        "SegmentFormsExpected",
        SEGMENT.format("(64 + 56 * 7)", 4, 3),
    ),
    "segment-writable-code": (
        [("Elf", "(1, [4, 5, 6])", "(1, [4, 5, 6, 7])")],
        "SegmentFormsExpected",
        SEGMENT.format("(64 + 56 * 2 + 4)", 4, 7),
    ),
    "segment-flags": (
        [
            (
                "Elf",
                "(segmentForms.lookup result.kind).any (·.contains result.flags)",
                "(segmentForms.lookup result.kind).isSome",
            )
        ],
        "SegmentFormsExpected",
        SEGMENT.format("(64 + 56 * 7 + 4)", 4, 6),
    ),
    "segment-memory": (
        [
            (
                "Elf",
                "result.offset + result.size ≤ file.size && result.size ≤ result.memory",
                "result.offset + result.size ≤ file.size",
            )
        ],
        "SegmentFormsExpected",
        SEGMENT.format("(64 + 56 * 7 + 40)", 8, 0),
    ),
    "segment-order": (
        drop("  requireOrdered 0 (found.filter isLoad)\n"),
        "SegmentFormsExpected",
        SEGMENT.format("(64 + 56 * 2 + 16)", 8, 0),
    ),
    # line number programs, tables, attributes and units
    "line-define-file": (
        [
            (
                "LineInfo",
                "| 4, _ => continue_ after state",
                "| 4, _ | 3, _ => continue_ after state",
            )
        ],
        "LineProgramExpected",
        RUN.format("no_extended", "[0, 1, 3]", 3, "[]"),
    ),
    "line-user-operation": (
        [
            (
                "LineInfo",
                "| 4, _ => continue_ after state",
                "| 4, _ | 0x80, _ => continue_ after state",
            )
        ],
        "LineProgramExpected",
        RUN.format("no_extended", "[0, 1, 0x80]", 3, "[]"),
    ),
    "line-address-size": (
        [("LineInfo", "| 2, 9 => continue_ after", "| 2, _ => continue_ after")],
        "LineProgramExpected",
        RUN.format("no_extended", "[0, 5, 2, 0, 0, 0, 0, 0, 0, 0, 0]", 7, "[]"),
    ),
    "line-file-0": (
        [
            (
                "LineInfo",
                '  require (0 < state.fileIndex) s!"byte {offset}: no file 0"\n',
                "",
            )
        ],
        "LineProgramExpected",
        RUN.format(
            "no_file", "[4, 0, 1, 0, 1, 1]", 6, '[(0, some ("a.py", 1)), (0, none)]'
        ),
    ),
    "line-abbreviations": (
        [("LineInfo", '  file.expect (start + 6) 4 0 "abbreviation offset"\n', "")],
        "UnitExpected",
        UNIT.format(6, 4, 1),
    ),
    "line-unit-version": (
        [("LineInfo", '  file.expect (start + 4) 2 4 "DWARF version"\n', "")],
        "UnitExpected",
        UNIT.format(4, 2, 3),
    ),
    "line-address-width": (
        [("LineInfo", '  file.expect (start + 10) 1 8 "address size"\n', "")],
        "UnitExpected",
        UNIT.format(10, 1, 4),
    ),
    "line-opcode-table": (
        [
            (
                "LineInfo",
                '  file.expect (start + 15) 13 0x0100000100000001010101000d "standard line opcodes"\n',
                "",
            )
        ],
        "LineTableExpected",
        TABLE.format(27, 1, 2),
    ),
    "line-table-version": (
        [
            (
                "LineInfo",
                '  file.expect (start + 4) 2 4 "DWARF line table version"\n',
                "",
            )
        ],
        "LineTableExpected",
        TABLE.format(4, 2, 3),
    ),
    "line-operations": (
        [
            (
                "LineInfo",
                '  file.expect (start + 11) 1 1 "operations per instruction"\n',
                "",
            )
        ],
        "LineTableExpected",
        TABLE.format(11, 1, 2),
    ),
    "form-strx1": (
        [("LineInfo", "| 0x0b | 0x0c => return", "| 0x0b | 0x0c | 0x1a => return")],
        "AttributeFormsExpected",
        FORM.format("0x1a", 1, 1),
    ),
    "form-reference": (
        [("LineInfo", "| 0x01 | 0x07 => return", "| 0x01 | 0x07 | 0x20 => return")],
        "AttributeFormsExpected",
        FORM.format("0x20", 1, 8),
    ),
    "form-line-string": (
        [
            (
                "LineInfo",
                "| 0x06 | 0x0e | 0x13 | 0x17 => return",
                "| 0x06 | 0x0e | 0x13 | 0x17 | 0x1f => return",
            )
        ],
        "AttributeFormsExpected",
        FORM.format("0x1f", 1, 4),
    ),
    # names
    "target-conditional": (
        [
            (
                "Targets",
                "| .branch offset | .cbranch _ offset => some (next + offset)",
                "| .branch offset => some (next + offset)",
            )
        ],
        "TargetsExpected",
        (
            "ahead (table := [some (.cbranch .scc0 (-5), 1), some (.endpgm, 1)]) (instr := .cbranch .scc0 (-5)) "
            "(size := 1) (by decide +kernel) (by decide +kernel) (by decide)"
        ),
    ),
    "message-continues": (
        [
            (
                "Targets",
                's!"word {code.length - (rest.length + 1)}: does not continue at an instruction"',
                '"does not continue at an instruction"',
            )
        ],
        "TargetMessagesExpected",
        "fun holds => absurd (((holds [some (.nop 1, 1)] []).2.2 (.nop 1) 1 (by decide)).2 (by simp)) (by decide +kernel)",
    ),
    "message-ahead": (
        [
            (
                "Targets",
                's!"word {pc}: branches in front of the code"',
                '"branches in front of the code"',
            )
        ],
        "TargetMessagesExpected",
        "fun holds => absurd (((holds [some (.branch (-5), 1)] []).2.2 (.branch (-5)) 1 (by decide)).1 (by decide)) (by decide +kernel)",
    ),
    "target-behind": (
        [
            (
                "Targets",
                "find? (!isInstruction code ·)",
                "find? (fun target => decide (target < code.length) && !isInstruction code target)",
            )
        ],
        "TargetMessagesExpected",
        (
            "fun holds => absurd ((((holds [some (.branch 5, 1)] []).2.2 (.branch 5) 1 (by decide)).2 6 (by decide)).1 (by decide)) "
            "(by decide +kernel)"
        ),
    ),
    "target-open-end": (
        [
            (
                "Targets",
                "if (rest.drop (size - 1)).head?.join.isSome then",
                "if rest.isEmpty || (rest.drop (size - 1)).head?.join.isSome then",
            )
        ],
        "TargetMessagesExpected",
        "fun holds => absurd (((holds [some (.nop 1, 1)] []).2.2 (.nop 1) 1 (by decide)).2 (by simp)) (by decide +kernel)",
    ),
    "symbol-local": (
        [
            (
                "Elf",
                "require (found.kind == kind && found.binding == 1)",
                "require (found.kind == kind && found.binding ≤ 1)",
            )
        ],
        "SymbolExpected",
        (
            'fun holds => absurd ((holds [textSection] [functionOf "f" 0 0 0x1000 4] "f" 2 '
            '(functionOf "f" 0 0 0x1000 4) textSection).1 (by decide +kernel)).2.2.1 (by decide)'
        ),
    ),
    "symbol-end": (
        [
            (
                "Elf",
                "found.address < owner.address + owner.size &&",
                "found.address ≤ owner.address + owner.size &&",
            )
        ],
        "SymbolExpected",
        (
            'fun holds => absurd ((holds [textSection] [functionOf "f" 0 1 0x1100 0] "f" 2 '
            '(functionOf "f" 0 1 0x1100 0) textSection).1 (by decide +kernel)).2.2.2.2.2.1 (by decide)'
        ),
    ),
    "register-accum-offset": (
        [
            (
                "Registers",
                "if r < accReg then a.hasVgpr r",
                "if r < accReg then a.hasVgpr r || r == a.accumOffset",
            )
        ],
        "RegisterMessagesExpected",
        (
            "fun holds => absurd ((((holds ⟨104, 8, 4⟩ 0 1 []).2.2 (.vop1 .mov 4 (.scalar (.lit 0))) 1).2 (by decide)).1 [] 4 [] "
            "(by decide) (by simp) (by decide)) (by decide +kernel)"
        ),
    ),
    "recover-bare": (
        [
            (
                "SourceAsserts",
                "require (depth != 0 || (trimLeft text).head? == some '(')",
                "require true",
            )
        ],
        "MarksExpected",
        (
            'fun holds => absurd ((((holds "a.py" 2).2.2 "# TENSORLEAN_ASSERT".toList []).2 0 (.inl '
            "⟨[], [' '], [], rfl, by simp, by decide⟩)).2 ⟨[], _, rfl, by simp⟩ |>.1 rfl (by decide +kernel)) "
            "(by decide +kernel)"
        ),
    ),
    "line-range": (
        [
            (
                "LineInfo",
                '  require (0 < lineRange) s!"byte {start + 14}: line range 0"\n',
                "",
            )
        ],
        "LineTableExpected",
        TABLE.format(14, 1, 0),
    ),
    "message-entry": (
        [
            (
                "Kernel",
                's!"word {pc}: entry point inside an instruction"',
                '"entry point inside an instruction"',
            )
        ],
        "EntryMessagesExpected",
        (
            "fun holds => absurd (holds (kernelOf []) [] [] [] 0 (by decide +kernel) (by decide +kernel) "
            "(by decide +kernel) (by simp) (by decide +kernel)) (by decide +kernel)"
        ),
    ),
    "entry-unchecked": (
        [("Kernel", "require (isInstruction code pc)", "require true")],
        "EntryMessagesExpected",
        (
            "fun holds => absurd (holds (kernelOf []) [] [] [] 0 (by decide +kernel) (by decide +kernel) "
            "(by decide +kernel) (by simp) (by decide +kernel)) (by decide +kernel)"
        ),
    ),
    "message-private": (
        [("Registers", 's!"private word {r - scratchReg}"', 's!"private word {r}"')],
        "RegisterMessagesExpected",
        (
            "fun holds => absurd ((((holds ⟨104, 8, 4⟩ 0 1 []).2.2 (.vop1 .mov 600 (.scalar (.lit 0))) 1).2 (by decide)).1 [] 600 [] "
            "(by decide) (by simp) (by decide)) (by decide +kernel)"
        ),
    ),
    "private-short": (
        [
            (
                "Registers",
                "4 * (r - scratchReg + 1) ≤ privateBytes",
                "4 * (r - scratchReg + 2) ≤ privateBytes",
            )
        ],
        "RegisterMessagesExpected",
        (
            "fun holds => absurd ((((holds ⟨104, 8, 4⟩ 4 1 []).2.2 (.vop1 .mov 512 (.scalar (.lit 0))) 1).2 (by decide)).2 (by decide)) "
            "(by decide +kernel)"
        ),
    ),
    "private-last": (
        [
            (
                "Registers",
                "4 * (r - scratchReg + 1) ≤ privateBytes",
                "4 * (r - scratchReg) ≤ privateBytes",
            )
        ],
        "RegisterMessagesExpected",
        (
            "fun holds => absurd ((((holds ⟨104, 8, 4⟩ 4 1 []).2.2 (.vop1 .mov 513 (.scalar (.lit 0))) 1).2 (by decide)).1 [] 513 [] "
            "(by decide) (by simp) (by decide)) (by decide +kernel)"
        ),
    ),
    "register-flat-scratch": (
        [
            (
                "Registers",
                "[vccReg, vccReg + 1, m0Reg,",
                "[102, 103, vccReg, vccReg + 1, m0Reg,",
            )
        ],
        "RegisterMessagesExpected",
        (
            "fun holds => absurd (((holds ⟨104, 8, 4⟩ 0 1 []).2.2 (.smov 102 (.reg 0)) 1).1 [] 102 [0] "
            "(by decide) (by simp) (by decide)) (by decide +kernel)"
        ),
    ),
    "message-symbol-none": (
        [("Elf", 's!"no symbol {name}"', '"no symbol"')],
        "SymbolMessagesExpected",
        'fun holds => absurd ((holds [] [] "f" 2).1 (by decide)) (by decide +kernel)',
    ),
    "message-symbol-several": (
        [("Elf", 's!"several symbols {name}"', '"several symbols"')],
        "SymbolMessagesExpected",
        (
            'fun holds => absurd ((holds [textSection] [functionOf "f" 0 1 0x1000 4, functionOf "f" 0 1 0x1000 4] "f" 2).2.1 '
            "(by decide +kernel)) (by decide +kernel)"
        ),
    ),
    "message-symbol-kind": (
        [("Elf", 's!"symbol {name}: kind or binding"', '"kind or binding"')],
        "SymbolMessagesExpected",
        (
            'fun holds => absurd ((((holds [textSection] [functionOf "f" 0 1 0x1000 4] "f" 1).2.2 '
            '(functionOf "f" 0 1 0x1000 4) (by decide +kernel)).2 textSection rfl).1 (by decide)) (by decide +kernel)'
        ),
    ),
    "symbol-narrow": (
        [
            (
                "Elf",
                "  | [found] => do\n    let some owner := sections[found.sectionIndex]?",
                "  | [found] => do\n    let some owner := (sections.take 12)[found.sectionIndex]?",
            )
        ],
        "SymbolExpected",
        (
            'fun holds => absurd ((holds (List.replicate 13 textSection) [functionOf "f" 12 1 0x1000 4] "f" 2 '
            '(functionOf "f" 12 1 0x1000 4) textSection).2 (by decide +kernel)) (by decide +kernel)'
        ),
    ),
    "symbol-size": (
        [
            (
                "Elf",
                "require (found.kind == kind && found.binding == 1)",
                "require (found.kind == kind && found.binding == 1 && found.size != 0)",
            )
        ],
        "SymbolExpected",
        (
            'fun holds => absurd ((holds [textSection] [functionOf "f" 0 1 0x1000 0] "f" 2 '
            '(functionOf "f" 0 1 0x1000 0) textSection).2 (by decide +kernel)) (by decide +kernel)'
        ),
    ),
    "symbol-weak": (
        [
            (
                "Elf",
                "require (found.kind == kind && found.binding == 1)",
                "require (found.kind == kind && found.binding != 0)",
            )
        ],
        "SymbolExpected",
        (
            'fun holds => absurd ((holds [textSection] [functionOf "f" 0 2 0x1000 4] "f" 2 '
            '(functionOf "f" 0 2 0x1000 4) textSection).1 (by decide +kernel)).2.2.1 (by decide)'
        ),
    ),
    "symbol-first": (
        [
            (
                "Elf",
                "  match symbols.filter (·.name == name) with\n  | [found] => do",
                "  match (symbols.filter (·.name == name)).take 1 with\n  | [found] => do",
            )
        ],
        "SymbolExpected",
        (
            'fun holds => absurd ((holds [textSection] [functionOf "f" 0 1 0x1000 4, functionOf "f" 0 1 0x1004 4] "f" 2 '
            '(functionOf "f" 0 1 0x1000 4) textSection).1 (by decide +kernel)).1 (by decide +kernel)'
        ),
    ),
    "message-argument": (
        [("Kernel", 'else s!"{k.name}: no argument {name}")', 'else "no argument")')],
        "ArgumentMessagesExpected",
        (
            'fun holds => absurd (((holds (withParams [some "a"])).2 "b").2.1 (by decide +kernel) (by decide +kernel)) '
            "(by decide +kernel)"
        ),
    ),
    "message-arguments": (
        [("Kernel", 's!"{k.name}: several arguments {name}"', '"several arguments"')],
        "ArgumentMessagesExpected",
        (
            'fun holds => absurd (((holds (withParams [some "a", some "a"])).2 "a").2.2 (by decide +kernel)) '
            "(by decide +kernel)"
        ),
    ),
    "argument-first": (
        [
            (
                "Kernel",
                "  match k.params.filter (·.name == some name) with",
                "  match (k.params.filter (·.name == some name)).take 1 with",
            )
        ],
        "ArgumentMessagesExpected",
        (
            'fun holds => absurd (((holds (withParams [some "a", some "a"])).2 "a").2.2 (by decide +kernel)) '
            "(by decide +kernel)"
        ),
    ),
    # modes, loading and the target. `mutate_frontend.py` changes these too, but there only a proof script fails
    "load-unchecked": (
        [("Load", "let table ← kernel.checkedCode", "let table ← kernel.code")],
        "LoadExpected",
        "fun holds => absurd (holds unallocated (by decide +kernel)).2.1 (by decide +kernel)",
    ),
    "mode-standard": (
        [
            (
                "Kernel",
                "Decode.codeInMode k.target k.descriptor.mode k.words",
                "Decode.codeInMode k.target .standard k.words",
            )
        ],
        "CodeExpected",
        (
            "fun holds => absurd (holds flushingKernel (value flushingKernel.checkedCode) (by decide +kernel)).1 "
            "(by decide +kernel)"
        ),
    ),
    "mode-kept": (
        [
            (
                "DecodeMode",
                "require (table[next.toNat]?.all (· == mode))",
                "require true",
            )
        ],
        "ModeChangesExpected",
        "fun holds => absurd holds.2.2.2.1 (by decide +kernel)",
    ),
    "mode-preloading": (
        [("DecodeMode", "require (table[64]?.all (· == mode))", "require true")],
        "ModeChangesExpected",
        "fun holds => absurd holds.2.2.2.2 (by decide +kernel)",
    ),
    "operand-scalar-shift": (
        [
            (
                "Semantics.Instr",
                "  | .shift64 _ _ amount value => scalarRegs amount ++ scalarRegs64 value",
                "  | .shift64 _ _ amount _ => scalarRegs amount",
            )
        ],
        "NamedReadsExpected",
        "scalar_read (instr := .shift64 .lshl 0 (.scalar (.lit 1)) (.scalar (.reg 50))) (r := 50) 1 (by decide) (by decide +kernel)",
    ),
    "operand-scalar-scale": (
        [
            (
                "Semantics.Instr",
                "  | .packFp8 _ _ _ _ _ _ scale | .unpackFp8 _ _ _ _ scale => optionalScalarRegs scale",
                "  | .packFp8 .. | .unpackFp8 .. => []",
            )
        ],
        "NamedReadsExpected",
        "scalar_read (instr := .unpackFp8 .gfx950 true 4 0 (some (.scalar (.reg 50)))) (r := 50) 0x40000000 (by decide) (by decide +kernel)",
    ),
    "operand-vector-shift": (
        [
            (
                "Semantics.Instr",
                "  | .shift64 _ _ amount value => srcRegs amount ++ srcRegs64 value",
                "  | .shift64 _ _ amount _ => srcRegs amount",
            )
        ],
        "NamedReadsExpected",
        "vector_read (instr := .shift64 .lshl 0 (.scalar (.lit 1)) (.vgpr 2)) (r := 2) 1 (by decide) (by decide +kernel)",
    ),
    "operand-vector-compare": (
        [
            (
                "Semantics.Instr",
                "  | .vcmpLtF64 _ a b => srcRegs64 a.source ++ srcRegs64 b.source",
                "  | .vcmpLtF64 _ a _ => srcRegs64 a.source",
            )
        ],
        "NamedReadsExpected",
        "vector_read (instr := .vcmpLtF64 4 ⟨.vgpr 0, false⟩ ⟨.vgpr 2, false⟩) (r := 3) 0x40000000 (by decide) (by decide +kernel)",
    ),
    "result-scalar": (
        [
            (
                "Semantics.Instr",
                "  | .vcmpSdwa _ dst _ _ => [dst, dst + 1]",
                "  | .vcmpSdwa _ dst _ _ => [dst]",
            )
        ],
        "NamedWritesExpected",
        "scalar_write (instr := .vcmpSdwa .ltF32 4 ⟨.vgpr 0, .word, false⟩ ⟨.vgpr 0, .word, false⟩) (dst := 5) rfl (.tail _ (.head _)) (by decide)",
    ),
    "result-vector": (
        [
            (
                "Semantics.Instr",
                "  | .dsReadTr8 _ dst _ _ | .unpackFp8 _ _ dst _ _",
                "  | .dsReadTr8 _ dst _ _",
            )
        ],
        "NamedWritesExpected",
        "vector_write (instr := .unpackFp8 .gfx950 false 4 0 none) (dst := 4) rfl (.head _) (by decide)",
    ),
    "result-load": (
        [
            (
                "Semantics.Instr",
                "  | .sload count dst _ _ | .sloadOffset count dst _ _ _ => block dst count",
                "  | .sload _ dst _ _ | .sloadOffset _ dst _ _ _ => [dst]",
            )
        ],
        "NamedMemoryExpected",
        "loaded (instr := .sload 2 4 0 0) (dst := 5) rfl (by decide) (by decide)",
    ),
    "literal-length-as-value": (
        [
            (
                "Lowering.Binding",
                "    | 'L' :: rest => skipArguments fuel (.type :: .list :: outer) rest",
                "    | 'L' :: rest => skipArguments fuel (.value :: .list :: outer) rest",
            )
        ],
        "AMDGPU.Lowering.Contract.EntryNameExact",
        "fun holds => absurd ((holds _ _).2 enumeration) (by decide +kernel)",
    ),
    "literal-type-skipped": (
        [
            (
                "Lowering.Binding",
                "else (identifier (char :: rest)).map fun (_, rest) => (.named, rest)",
                "else if char.isDigit then some (.value, rest) else none",
            )
        ],
        "AMDGPU.Lowering.Contract.EntryNameExact",
        "fun holds => absurd ((holds _ _).2 enumeration) (by decide +kernel)",
    ),
    "plain-arguments-unread": (
        [("Lowering.Binding", "    guard (argumentsRead after)\n", "")],
        "AMDGPU.Lowering.Contract.KernelNameExpected",
        "fun holds => absurd holds (by unfold AMDGPU.Lowering.Contract.KernelNameExpected; decide +kernel)",
    ),
    "descriptor-argument-unchecked": (
        [
            (
                "Lowering.Binding",
                "if descriptor.hasArgument then some descriptor else none",
                "some descriptor",
            ),
        ],
        "AMDGPU.Lowering.Contract.TensorMapFileExpected",
        "fun holds => absurd (holds .gfx950).2.1 (by decide +kernel)",
    ),
    "descriptor-two-arguments": (
        [
            (
                "Lowering.Binding",
                "| some one, some other => !one.agrees other",
                "| some _, some _ => false",
            ),
        ],
        "AMDGPU.Lowering.Contract.TensorMapFileExpected",
        "fun holds => absurd (holds .gfx950).2.2.2.2.2.2.2.2.1 (by decide +kernel)",
    ),
    "cluster-without-groups": (
        [
            (
                "Lowering.Binding",
                "some (x + 1), some (y + 1), some (z + 1)",
                "some x, some y, some z",
            ),
            (
                "Lowering.Binding",
                '("clusterDim.x", .compileTime (x + 1 : ℕ))',
                '("clusterDim.x", .compileTime (x : ℕ))',
            ),
            (
                "Lowering.Binding",
                '("clusterDim.y", .compileTime (y + 1 : ℕ))',
                '("clusterDim.y", .compileTime (y : ℕ))',
            ),
            (
                "Lowering.Binding",
                '("clusterDim.z", .compileTime (z + 1 : ℕ))',
                '("clusterDim.z", .compileTime (z : ℕ))',
            ),
        ],
        "AMDGPU.Lowering.Contract.TensorMapFileExpected",
        "fun holds => absurd (holds .gfx950).2.2.2.2.2.2.2.2.2.1 (by decide +kernel)",
    ),
    "comment-trailing": (
        [
            (
                "SourceAsserts",
                "def isComment (line : Line) : Bool := (trimLeft line).head? == some '#'",
                "def isComment (line : Line) : Bool := (trimLeft line).head? == some '#' || line.contains '#'",
            )
        ],
        "WrongRecoversExpected",
        "fun holds => absurd holds.2.1 (by decide +kernel)",
    ),
    "comment-trailing-marks": (
        [
            (
                "SourceAsserts",
                "def isComment (line : Line) : Bool := (trimLeft line).head? == some '#'",
                "def isComment (line : Line) : Bool := (trimLeft line).head? == some '#' || line.contains '#'",
            )
        ],
        "MarksExpected",
        'fun holds => absurd ((((holds "a.py" 2).2.2 "y  # z)".toList []).2 1 (.inr (by decide))).1 (codeLine (by decide +kernel))) (by decide +kernel)',
    ),
    "comment-tab-only": (
        [
            (
                "SourceAsserts",
                "def trimLeft (line : Line) : Line := line.dropWhile Char.isWhitespace",
                "def trimLeft (line : Line) : Line := line.dropWhile (fun char => char.isWhitespace || char == ';')",
            )
        ],
        "MarksExpected",
        'fun holds => absurd ((((holds "a.py" 2).2.2 ";# z)".toList []).2 1 (.inr (by decide))).1 (codeLine (by decide +kernel))) (by decide +kernel)',
    ),
    "trailing-blanks": (
        [
            (
                "SourceAsserts",
                "def trim (line : Line) : Line := (trimLeft (trimLeft line).reverse).reverse",
                "def trim (line : Line) : Line := trimLeft line",
            )
        ],
        "ExampleExpected",
        "blanksRefused (by kernel_rfl)",
    ),
    "setreg-wide": (
        [
            (
                "Decode",
                "offset + width ≤ 8 || offset == 23 && width == 1",
                "offset + width ≤ 32",
            )
        ],
        "SetregExpected",
        SETREG.format("0xba000201", "(.setMode 8 1 0 false, 2)"),
    ),
    "flush-fma-kept": (
        [
            (
                "DecodeMode",
                "return .flush target (.three op false) dst a b c",
                "return .fop3 target op dst a b c",
            )
        ],
        "InModeExpected",
        IN_MODE.format(
            "0x3c0",
            "(.fop3 .gfx950 .fma 2 ⟨.vgpr 0, false⟩ ⟨.vgpr 0, false⟩ ⟨.vgpr 0, false⟩)",
        ),
    ),
    "flush-compare-kept": (
        [
            (
                "DecodeMode",
                "| _ => .flushCompare op dst ⟨a, false, false⟩ ⟨b, false, false⟩",
                "| _ => .vcmp op dst a b",
            )
        ],
        "InModeExpected",
        IN_MODE.format(
            "0x3c0", "(.vcmp .ltF32 4 (.scalar (.lit 0)) (.scalar (.lit 0)))"
        ),
    ),
    "flush-packed-kept": (
        [
            (
                "DecodeMode",
                "return .flushPacked target .fma dst (pair a) (pair b) (pair c)",
                "return .pkFma target dst a b c",
            )
        ],
        "InModeExpected",
        IN_MODE.format("0x3c0", "(.pkFma .gfx950 2 0 0 0)"),
    ),
    "flush-fp8-passes": (
        [
            (
                "DecodeMode",
                '.error "FP8 conversion with flushed denormals"',
                "return own",
            )
        ],
        "InModeExpected",
        IN_MODE.format("0x3c0", "(.packFp8 .gfx950 false false 2 0 0 none)"),
    ),
    "flush-dpp-passes": (
        [
            (
                "DecodeMode",
                "  | .fop2Dpp target _ keep op dst a b select => return .fop2Dpp target true keep op dst a b select\n",
                "  | .fop2Dpp .. => return own\n",
            )
        ],
        "InModeExpected",
        IN_MODE.format("0x3c0", "(.fop2Dpp .gfx950 false true .add 2 0 0 .rowBcast31)"),
    ),
    "flush-lds-add-passes": (
        [
            (
                "DecodeMode",
                'require (!(op matches .addF32 _)) "LDS float addition with flushed denormals"',
                'require true ""',
            )
        ],
        "InModeExpected",
        IN_MODE.format("0x3c0", "(.atomic (.addF32 .gfx950) none (.lds 0 0) 0 0)"),
    ),
    "ieee-clamp-unneeded": (
        [
            (
                "DecodeMode",
                "| .fclamp2 .. | .fclamp3 .. => true",
                "| .fclamp2 .. | .fclamp3 .. => false",
            )
        ],
        "InModeExpected",
        IN_MODE.format(
            "0x0f0", "(.fclamp2 .gfx950 .add 2 ⟨.vgpr 0, false⟩ ⟨.vgpr 0, false⟩)"
        ),
    ),
    "ieee-max3-unneeded": (
        [("DecodeMode", "=> op ≠ .fma", "=> false")],
        "InModeExpected",
        IN_MODE.format(
            "0x0f0",
            "(.fop3 .gfx950 .max3 2 ⟨.vgpr 0, false⟩ ⟨.vgpr 0, false⟩ ⟨.vgpr 0, false⟩)",
        ),
    ),
    "overflow-mfma-passes": (
        [
            (
                "DecodeMode",
                " | .vop2 (.cvtPkF16F32 _) .. | .mfma .. =>",
                " | .vop2 (.cvtPkF16F32 _) .. =>",
            )
        ],
        "InModeExpected",
        IN_MODE.format("0x8003f0", "(.mfma .gfx950 .m32x32x8 0 0 0 (.inr 0))"),
    ),
    "overflow-binary16-passes": (
        [
            (
                "DecodeMode",
                '| .f16 .. | .pkF16 .. => .error "binary16 operation with FP16_OVFL"',
                '| .f16 .. => .error "binary16 operation with FP16_OVFL"',
            )
        ],
        "InModeExpected",
        IN_MODE.format(
            "0x8003f0",
            "(.pkF16 .gfx950 .add 2 (⟨.vgpr 0, false, false⟩, ⟨.vgpr 0, false, false⟩) (⟨.vgpr 0, false, false⟩, ⟨.vgpr 0, false, false⟩) (⟨.vgpr 0, false, false⟩, ⟨.vgpr 0, false, false⟩))",
        ),
    ),
    "flush-sdwa-passes": (
        [
            (
                "DecodeMode",
                'require (op matches .i32 _ | .u32 _ | .u16 _) "SDWA with flushed denormals"',
                'require true ""',
            )
        ],
        "InModeExpected",
        IN_MODE.format(
            "0x3c0",
            "(.vcmpSdwa .ltF32 4 ⟨.vgpr 0, .word, false⟩ ⟨.vgpr 0, .word, false⟩)",
        ),
    ),
    "flush-again": (
        [
            (
                "DecodeMode",
                '| .flush .. | .flushCompare .. | .flushPacked .. | .flushScale .. | .flushFmas .. | .movIndexed .. =>\n    .error "instruction that already has a mode"',
                "| .flush .. | .flushCompare .. | .flushPacked .. | .flushScale .. | .flushFmas .. | .movIndexed .. => return own",
            )
        ],
        "InModeExpected",
        IN_MODE.format("0x3c0", "(.movIndexed 8 2 0)"),
    ),
    "index-accumulation": (
        [
            (
                "DecodeMode",
                "require (dst < accReg && src < accReg)",
                "require (dst < accReg)",
            )
        ],
        "InModeExpected",
        IN_MODE.format("0x80003f0", "(.vop1 .mov 2 (.vgpr 300))"),
    ),
    "target-subarch": (
        [("Elf", '| .gfx950 => "amdgpu9.50"', '| .gfx950 => "amdgpu9.40"')],
        "SubarchTargetExpected",
        "fun holds => absurd holds.1 (by decide +kernel)",
    ),
    # annotated copies
    "recover-plain": (
        [
            (
                "AssertedSource",
                "  let marked ← marks name 1 0 annotated\n",
                '  let marked ← marks name 1 0 annotated\n  require (marked.any fun mark => decide (mark ≠ .source)) "no assertion"\n',
            )
        ],
        "RecoverCompleteExpected",
        'fun holds => absurd (holds "a.py" plainCopy).1 (by decide +kernel)',
    ),
    "recover-message": (
        [
            (
                "AssertedSource",
                "  let marked ← marks name 1 0 annotated\n",
                '  let marked ← match marks name 1 0 annotated with | .ok marked => .ok marked | .error _ => .error "not an annotated copy"\n',
            )
        ],
        "RecoverCompleteExpected",
        'fun holds => absurd (holds "a.py" ["# TENSORLEAN_ASSERT".toList]).1 (by decide +kernel)',
    ),
    "recover-code": (
        [
            (
                "SourceAsserts",
                'require (isComment line) s!"{name}:{number}: an assertion continues on comment lines only"',
                'require true ""',
            )
        ],
        "MarksExpected",
        (
            'fun holds => absurd ((((holds "a.py" 2).2.2 "y)".toList []).2 1 (.inr (by decide))).1 (codeLine (by decide +kernel))) '
            "(by decide +kernel)"
        ),
    ),
    "recover-behind": (
        [
            (
                "SourceAsserts",
                'require ((trim behind).isEmpty) s!"{name}:{number}: text behind the assertion"',
                'require true ""',
            )
        ],
        "MarksExpected",
        (
            'fun holds => absurd ((((holds "a.py" 2).2.2 "# y) z".toList []).2 1 (.inr (by decide))).2 ⟨[], _, rfl, by simp⟩ '
            "|>.2 (.inl (by decide)) |>.1 (by decide +kernel)) (by decide +kernel)"
        ),
    ),
    "recover-open": (
        [
            (
                "SourceAsserts",
                's!"{name}:{number}: assertion without its closing parenthesis"',
                's!"{name}: assertion without its closing parenthesis"',
            )
        ],
        "MarksExpected",
        'fun holds => absurd ((holds "a.py" 2).2.1 1 (by decide)) (by decide +kernel)',
    ),
    "copy-prefix": (
        [
            (
                "SourceAsserts",
                "  | number, _, _ => some number",
                "  | _, [], _ => none\n  | number, _, _ => some number",
            )
        ],
        "RecoverExpected",
        (
            'fun holds => absurd ((holds "a.py" ["x = 1".toList] ["x = 1".toList] [.source] (by decide +kernel)).2.2.2 '
            "plainCopy [] (by rfl)) (by decide +kernel)"
        ),
    ),
    "source-line-last": (
        [
            (
                "AssertedSource",
                "  else some ((marked.take line).countP (· = .source))",
                "  else some ((marked.take line).countP (· = .source) + (if marked.length = line then 1 else 0))",
            )
        ],
        "SourceLineExpected",
        (
            'fun holds => absurd (((holds "a.py" plainCopy plainCopy [.source, .source] (by decide +kernel)).1 2 3 '
            "(by decide +kernel)).2.2) (by decide +kernel)"
        ),
    ),
}


def source(module: str) -> Path:
    return LEAN / (module.replace(".", "/") + ".lean")


def modules() -> list[str]:
    """The modules the refutations import, each behind those it imports."""
    order: list[str] = []

    def visit(module: str) -> None:
        if module in order:
            return
        for name in IMPORT.findall(source(module).read_text()):
            visit(name)
        order.append(module)

    for name in IMPORT.findall(PRELUDE.read_text()):
        visit(name)
    return order


def lean(path: Path, root: Path, library: Path, *options: str) -> tuple[bool, str]:
    packages = sorted((LEAN / ".lake/packages").glob("*/.lake/build/lib/lean"))
    environment = dict(os.environ, LEAN_PATH=":".join(map(str, [library, *packages])))
    done = subprocess.run(
        ["lean", f"--root={root}", "-DautoImplicit=false", *options, path],
        cwd=LEAN,
        env=environment,
        text=True,
        capture_output=True,
        check=False,
    )
    return done.returncode == 0, done.stdout + done.stderr


def compile_changed(changes, place: Path, order: list[str]) -> str | None:
    """Compile what depends on the changes into a library beside the built one. The result is an error."""
    library, sources = place / "lib", place / "src"
    shutil.copytree(BUILT / "AMDGPU", library / "AMDGPU", copy_function=os.symlink)
    for other in BUILT.iterdir():
        if other.name != "AMDGPU":
            (library / other.name).symlink_to(other)
    texts: dict[str, str] = {}
    for module, text, replacement in changes:
        name = f"AMDGPU.{module}" if "." in module else f"AMDGPU.Frontend.{module}"
        before = texts.get(name, source(name).read_text())
        if before.count(text) != 1:
            return f"{module}.lean has {before.count(text)} places with: {text}"
        texts[name] = before.replace(text, replacement)
    stale: set[str] = set()
    for module in order:
        text = texts.get(module, source(module).read_text())
        if module not in texts and stale.isdisjoint(IMPORT.findall(text)):
            continue
        stale.add(module)
        path = sources / source(module).relative_to(LEAN)
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)
        data = source(module).with_suffix("")
        if data.is_dir() and not path.with_suffix("").exists():
            path.with_suffix("").symlink_to(data)
        compiled = library / (module.replace(".", "/") + ".olean")
        compiled.unlink()
        built, output = lean(path, sources, library, "-o", str(compiled))
        if not built:
            return f"{module} does not compile\n{output}"
    return None


def refute(name: str, library: Path, place: Path) -> tuple[bool, str]:
    _, statement, proof = MUTANTS[name]
    path = place / f"{name}.lean"
    path.write_text(
        f"{PRELUDE.read_text()}\ntheorem refuted : ¬{statement} :=\n  {proof}\n"
    )
    return lean(path, place, library)


def run(name: str, scratch: Path, order: list[str]) -> tuple[bool, str]:
    place = scratch / name
    shutil.rmtree(place, ignore_errors=True)
    place.mkdir(parents=True)
    log = scratch / f"{name}.log"
    unchanged, _ = refute(name, BUILT, place)
    if unchanged:
        return False, "refuted without the change"
    problem = compile_changed(MUTANTS[name][0], place, order)
    if problem:
        log.write_text(problem)
        return False, f"no verdict, {problem.splitlines()[0]}"
    refuted, output = refute(name, place / "lib", place)
    log.write_text(output)
    shutil.rmtree(place)
    statement = MUTANTS[name][1]
    return (
        refuted,
        f"{statement} is false" if refuted else f"no refutation of {statement}",
    )


def main() -> int:
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    parser.add_argument("names", nargs="*", metavar="name")
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--jobs", type=int, default=1)
    args = parser.parse_args()
    unknown = set(args.names) - set(MUTANTS)
    if unknown:
        parser.error(f"unknown mutants: {', '.join(sorted(unknown))}")
    names = args.names or list(MUTANTS)
    order = modules()
    args.scratch.mkdir(parents=True, exist_ok=True)
    built, output = lean(PRELUDE, PRELUDE.parent, BUILT)
    if not built:
        print(output)
        return 1
    failed = 0
    with ThreadPoolExecutor(args.jobs) as pool:
        results = pool.map(lambda name: run(name, args.scratch, order), names)
        for name, (good, text) in zip(names, results):
            failed += not good
            print(f"{'ok  ' if good else 'FAIL'} {name}: {text}", flush=True)
    print(f"{len(names) - failed} of {len(names)} statements refuted")
    return bool(failed)


if __name__ == "__main__":
    raise SystemExit(main())
