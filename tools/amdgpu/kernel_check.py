#!/usr/bin/env python3
"""Recheck one shard of the compiled AMDGPU modules of lean/ with the Lean kernel.

The shards of one build are disjoint and together have every module. leanchecker takes its arguments as
prefixes, so a module stays in one shard with its submodules. The shard fails unless leanchecker reports
exactly its modules.
"""

import argparse
import re
from pathlib import Path

from verify import ROOT, compiled, module_name, run


def source_modules(package):
    return {
        module_name(path.relative_to(package))
        for path in (package / "AMDGPU").rglob("*.lean")
    }


def module_sizes(package, modules):
    """The compiled size of every module, as a measure of the work to check it."""
    sizes = {}
    for module in modules:
        olean = (compiled(package) / Path(*module.split("."))).with_suffix(".olean")
        if not olean.is_file():
            raise ValueError(f"module {module} is not compiled")
        # A module may have further parts, such as .olean.private.
        sizes[module] = sum(
            part.stat().st_size for part in olean.parent.glob(olean.name + "*")
        )
    return sizes


def shards(sizes, count):
    """Divide the modules into `count` sets of similar size."""
    groups = {}
    for module in sorted(sizes):
        parts = module.split(".")
        prefixes = (".".join(parts[:length]) for length in range(1, len(parts) + 1))
        first = next(prefix for prefix in prefixes if prefix in sizes)
        groups.setdefault(first, set()).add(module)
    weights = {
        first: sum(sizes[module] for module in group)
        for first, group in groups.items()
    }
    divided = [set() for _ in range(count)]
    loads = [0] * count
    for first in sorted(groups, key=lambda first: (-weights[first], first)):
        smallest = loads.index(min(loads))
        divided[smallest] |= groups[first]
        loads[smallest] += weights[first]
    return divided


def check(package, modules):
    output = run(["lake", "env", "leanchecker", "-v", *sorted(modules)], package)
    checked = set(re.findall(r"^replaying (\S+)$", output, re.MULTILINE))
    if checked != modules:
        raise ValueError(
            f"modules not checked: {sorted(modules - checked)}, "
            f"compiled modules without a source: {sorted(checked - modules)}"
        )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--shard", type=int, required=True, help="from 1 to --of")
    parser.add_argument("--of", type=int, required=True, help="number of shards")
    args = parser.parse_args()
    if not 1 <= args.shard <= args.of:
        parser.error("--shard must be from 1 to --of")
    package = ROOT / "lean"
    sizes = module_sizes(package, source_modules(package))
    modules = shards(sizes, args.of)[args.shard - 1]
    if not modules:
        raise ValueError(f"shard {args.shard} of {args.of} is empty")
    print(f"Checking {len(modules)} of {len(sizes)} modules", flush=True)
    check(package, modules)
    print(f"Checked {len(modules)} modules")


if __name__ == "__main__":
    main()
