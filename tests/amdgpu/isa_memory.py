#!/usr/bin/env python3
"""Two workgroups that hand over words in global memory, and the values that each of them finds.

  isa_memory.py --target gfx942 --output memory.json

`A` and `B` are single waves of two workgroups. Where one waits for the other, it polls a flag with an
atomic operation that adds 0, and the other raises the flag after `s_waitcnt vmcnt(0)`. Every round has words of its
own. Each case counts the results by value, apart for pairs on one XCC, which share an L2 cache, and pairs on two.

* `handoff`: A changes a word from 0 to 1 with a plain store. B then reads it with an atomic operation that adds 0.
* `handoff_writeback`: the same with `buffer_wbl2 sc1` before the wait of A.
* `handoff_cached`: the same as `handoff_writeback`, and B has loaded the old word with a plain load before.
* `handoff_invalidate`: the same as `handoff` with `buffer_inv sc1` in B and nothing in A.
* `handoff_wide_store`: the same as `handoff` with a store of A that has `sc1` set.
* `load`, `load_writeback`, `load_invalidate`, `load_synchronized`: B has loaded the old word before, and reads the new
  one with a plain load. The last has both the write-back of A and the invalidation of B.
* `overwrite`: A stores 1, B then stores 2. The result is what the host finds after the dispatch.
* `overwrite_writeback`: the same with a write-back of A before the flag.
* `overwrite_late`: A stores 1, B then stores 2 and writes back, and then A writes back.
* `own_late`: after `overwrite_late`, B invalidates its caches and loads the word that it stored itself.
* `atomic_late`: A stores 1, B then adds 16 atomically, and then A writes back. The result is the final word.
* `atomic_seen`: the same, and the result is what the atomic operation of B returned.
* `own_atomic`: A stores 1, waits and reads the word with an atomic operation.
* `own_load`: A loads the word, adds 1 to it atomically, and loads it again without an invalidation.
* `neighbours`: A stores to byte 0 and B to byte 1 of one word without an order. The result is the final word.
* `neighbour_atomic`: A stores to one word of a cache line while B adds 1 atomically to the next. The result is the word of B.
* `workgroup_atomic`, `workgroup_load`: the waves A and B are in one workgroup and meet at `s_barrier`.
* `next_dispatch`: A stores 1, and B of a later dispatch reads the word with an atomic operation.
"""

import argparse
import json
import platform
import subprocess
import tempfile
from datetime import datetime, timezone
from pathlib import Path

PAIRS, ROUNDS, RUNS = 48, 400, 10
# The dispatcher gives neighbouring workgroups to the XCCs in turn. Half of the runs pair workgroups at this distance,
# which is the number of XCCs of the device, so that both are on one.
XCCS = 8
STORE = "global_store_dword %[x], %[one], off; "
STORE_TWO = "global_store_dword %[x], %[two], off; "
WAIT = "s_waitcnt vmcnt(0); "
WRITE_BACK, INVALIDATE = "buffer_wbl2 sc1; ", "buffer_inv sc1; "
READ = "global_atomic_add %[seen], %[x], %[zero], off sc0; " + WAIT
LOAD = "global_load_dword %[seen], %[x], off; " + WAIT


def raise_flag(name):
    return f"{WAIT}global_atomic_add %[{name}], %[one], off; {WAIT}"


def poll(name):
    return f"1: global_atomic_add %[flag], %[{name}], %[zero], off sc0; {WAIT}v_readfirstlane_b32 s40, %[flag]; s_cmp_eq_u32 s40, 0; s_cbranch_scc1 1b; "


FIRST, SECOND = raise_flag("f"), raise_flag("g")
AFTER_FIRST, AFTER_SECOND = poll("f"), poll("g")
WARM = LOAD + SECOND  # B has the old word in its caches.
BARRIER = "s_barrier; "
# The code of A and of B, which of them gives the result (or the final word), and the values the machine model allows.
CASES = {
    "handoff": (STORE + FIRST, AFTER_FIRST + READ, "B", {0, 1}),
    "handoff_writeback": (STORE + WRITE_BACK + FIRST, AFTER_FIRST + READ, "B", {1}),
    "handoff_cached": (
        AFTER_SECOND + STORE + WRITE_BACK + FIRST,
        WARM + AFTER_FIRST + READ,
        "B",
        {1},
    ),
    "handoff_invalidate": (STORE + FIRST, AFTER_FIRST + INVALIDATE + READ, "B", {0, 1}),
    "handoff_wide_store": (
        STORE.replace("off;", "off sc1;") + FIRST,
        AFTER_FIRST + READ,
        "B",
        {0, 1},
    ),
    "load": (AFTER_SECOND + STORE + FIRST, WARM + AFTER_FIRST + LOAD, "B", {0, 1}),
    "load_writeback": (
        AFTER_SECOND + STORE + WRITE_BACK + FIRST,
        WARM + AFTER_FIRST + LOAD,
        "B",
        {0, 1},
    ),
    "load_invalidate": (
        AFTER_SECOND + STORE + FIRST,
        WARM + AFTER_FIRST + INVALIDATE + LOAD,
        "B",
        {0, 1},
    ),
    "load_synchronized": (
        AFTER_SECOND + STORE + WRITE_BACK + FIRST,
        WARM + AFTER_FIRST + INVALIDATE + LOAD,
        "B",
        {1},
    ),
    "overwrite": (STORE + FIRST, AFTER_FIRST + STORE_TWO + WAIT, "final", {1, 2}),
    "overwrite_writeback": (
        STORE + WRITE_BACK + FIRST,
        AFTER_FIRST + STORE_TWO + WAIT,
        "final",
        {2},
    ),
    "overwrite_late": (
        STORE + FIRST + AFTER_SECOND + WRITE_BACK + WAIT,
        AFTER_FIRST + STORE_TWO + WRITE_BACK + SECOND,
        "final",
        {1, 2},
    ),
    "own_late": (
        STORE + FIRST + AFTER_SECOND + WRITE_BACK + raise_flag("h"),
        AFTER_FIRST
        + STORE_TWO
        + WRITE_BACK
        + SECOND
        + poll("h")
        + INVALIDATE
        + LOAD,
        "B",
        {1, 2},
    ),
    "atomic_late": (
        STORE + FIRST + AFTER_SECOND + WRITE_BACK + WAIT,
        AFTER_FIRST + "global_atomic_add %[x], %[sixteen], off; " + SECOND,
        "final",
        {1, 16, 17},
    ),
    "atomic_seen": (
        STORE + FIRST + AFTER_SECOND + WRITE_BACK + WAIT,
        AFTER_FIRST
        + "global_atomic_add %[seen], %[x], %[sixteen], off sc0; "
        + SECOND,
        "B",
        {0, 1},
    ),
    "own_atomic": (STORE + WAIT + READ, "", "A", {1}),
    "own_load": (
        LOAD + "global_atomic_add %[x], %[one], off; " + WAIT + LOAD,
        "",
        "A",
        {0, 1},
    ),
    "neighbours": (
        "global_store_byte %[x], %[one], off; " + WAIT,
        "global_store_byte %[x], %[two], off offset:1; " + WAIT,
        "final",
        {0x201},
    ),
    "neighbour_atomic": (
        STORE + WAIT + FIRST,
        "global_atomic_add %[x], %[one], off offset:4; "
        + AFTER_FIRST
        + "global_atomic_add %[x], %[one], off offset:4; "
        + WAIT,
        "final_next",
        {2},
    ),
    "workgroup_atomic": (STORE + WAIT + BARRIER, BARRIER + READ, "B", {1}),
    "workgroup_load": (
        BARRIER + STORE + WAIT + BARRIER,
        LOAD + BARRIER + BARRIER + LOAD,
        "B",
        {1},
    ),
}
ONE_GROUP = ("workgroup_atomic", "workgroup_load")


def block(code):
    code = code.replace("; ", "\\n ")
    return f'''asm volatile("{code}" : [seen] "+&v"(seen), [flag] "=&v"(flag) : [x] "v"(x), [f] "v"(x + 32), [g] "v"(x + 64), [h] "v"(x + 96),
      [zero] "v"(0u), [one] "v"(1u), [two] "v"(2u), [sixteen] "v"(16u) : "s40", "scc", "memory");'''


def kernel(name, first, second):
    member = "threadIdx.x / 64" if name in ONE_GROUP else "blockIdx.x / distance % 2"
    pair = "blockIdx.x" if name in ONE_GROUP else "blockIdx.x / (2 * distance) * distance + blockIdx.x % distance"
    barriers = 'asm volatile("s_barrier");' if name in ONE_GROUP else ""
    return f"""
__global__ void {name}(uint32_t* words, uint32_t* results, uint32_t* places, uint32_t distance) {{
  if (threadIdx.x % 64) return;
  const uint32_t member = {member}, pair = {pair};
  uint32_t place;
  asm volatile("s_getreg_b32 %0, hwreg(HW_REG_XCC_ID, 0, 4)" : "=s"(place));
  places[2 * pair + member] = place;
  for (uint32_t round = 0; round < {ROUNDS}; ++round) {{
    uint32_t* x = words + 128 * (round * {PAIRS} + pair);
    uint32_t seen = 0, flag;
    if (member == 0) {{ {block(first)} }} else {{ {block(second)} }}
    results[2 * (round * {PAIRS} + pair) + member] = seen;
    {barriers}
  }}
}}
"""


KERNELS = "".join(
    kernel(name, first, second) for name, (first, second, _, _) in CASES.items()
)
RESULTS = ("A", "B", "final", "final_next")
LAUNCHES = "\n".join(
    f"""  status |= runs("{name}", {RESULTS.index(result)}, [&](uint32_t distance) {{
    {name}<<<{PAIRS if name in ONE_GROUP else 2 * PAIRS}, {128 if name in ONE_GROUP else 64}>>>(words, results, places, distance);
  }});"""
    for name, (_, _, result, _) in CASES.items()
)
SOURCE = f"""
// Generated by tests/amdgpu/isa_memory.py. Not a library kernel.
#include <hip/hip_runtime.h>
#include <cstdio>
#include <cstdlib>
#include <map>
#include <vector>
{KERNELS}
__global__ void store_all(uint32_t* words) {{
  if (threadIdx.x) return;
  uint32_t* x = words + 128 * blockIdx.x;
  asm volatile("global_store_dword %0, %1, off\\n s_waitcnt vmcnt(0)" :: "v"(x), "v"(1u) : "memory");
}}

__global__ void read_all(uint32_t* words, uint32_t* results, uint32_t count) {{
  if (threadIdx.x) return;
  // Another workgroup, and so mostly another XCC, than the one that stored the word.
  const uint32_t from = (blockIdx.x + 1) % count;
  uint32_t seen;
  asm volatile("global_atomic_add %0, %1, %2, off sc0\\n s_waitcnt vmcnt(0)" : "=&v"(seen) : "v"(words + 128 * from), "v"(0u) : "memory");
  results[from] = seen;
}}

int main(int argc, char** argv) {{
  hipDeviceProp_t device;
  hipGetDeviceProperties(&device, 0);
  std::printf("%s\\n", device.gcnArchName);
  const size_t cells = {ROUNDS} * {PAIRS};
  uint32_t *words, *results, *places;
  hipMalloc(&words, cells * 512);
  hipMalloc(&results, cells * 8);
  hipMalloc(&places, {PAIRS} * 8);
  std::vector<uint32_t> final(cells * 128), seen(cells * 2), place({PAIRS} * 2);
  auto report = [&](const char* name, std::map<uint32_t, uint32_t> (&counts)[2]) {{
    for (int apart = 0; apart < 2; ++apart)
      for (auto [value, count] : counts[apart]) std::printf("%s %d %u %u\\n", name, apart, value, count);
  }};
  auto runs = [&](const char* name, int source, auto launch) {{
    std::map<uint32_t, uint32_t> counts[2];
    for (int run = 0; run < {RUNS}; ++run) {{
      hipMemset(words, 0, cells * 512);
      hipDeviceSynchronize();
      launch(run % 2 ? std::atoi(argv[1]) : 1);
      if (hipDeviceSynchronize() != hipSuccess) return 1;
      hipMemcpy(final.data(), words, cells * 512, hipMemcpyDeviceToHost);
      hipMemcpy(seen.data(), results, cells * 8, hipMemcpyDeviceToHost);
      hipMemcpy(place.data(), places, {PAIRS} * 8, hipMemcpyDeviceToHost);
      for (size_t cell = 0; cell < cells; ++cell) {{
        const size_t pair = cell % {PAIRS};
        const uint32_t value = source < 2 ? seen[2 * cell + source] : final[128 * cell + source - 2];
        ++counts[place[2 * pair] != place[2 * pair + 1]][value];
      }}
    }}
    report(name, counts);
    return 0;
  }};
  int status = 0;
{LAUNCHES}
  if (status) return status;
  std::map<uint32_t, uint32_t> counts[2];
  for (int run = 0; run < {RUNS}; ++run) {{
    hipMemset(words, 0, cells * 512);
    hipDeviceSynchronize();
    store_all<<<cells, 64>>>(words);
    read_all<<<cells, 64>>>(words, results, cells);
    if (hipDeviceSynchronize() != hipSuccess) return 1;
    hipMemcpy(seen.data(), results, cells * 4, hipMemcpyDeviceToHost);
    for (size_t cell = 0; cell < cells; ++cell) ++counts[1][seen[cell]];
  }}
  report("next_dispatch", counts);
}}
"""


def main():
    parser = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawTextHelpFormatter
    )
    parser.add_argument("--target", choices=("gfx942", "gfx950"), required=True)
    parser.add_argument("--output", type=Path, required=True)
    arguments = parser.parse_args()
    with tempfile.TemporaryDirectory(dir="/tmp") as directory:
        source, program = Path(directory) / "memory.hip", Path(directory) / "memory"
        source.write_text(SOURCE)
        subprocess.run(
            ["hipcc", "-O2", f"--offload-arch={arguments.target}", source, "-o", program],
            check=True,
        )  # fmt: skip
        device, *lines = subprocess.run(
            [program, str(XCCS)], stdout=subprocess.PIPE, text=True, check=True
        ).stdout.splitlines()
    if device.split(":")[0] != arguments.target:
        raise SystemExit(f"unexpected device {device}")
    allowed = {name: case[3] for name, case in CASES.items()} | {"next_dispatch": {1}}
    cases = {
        name: {"allowed": sorted(values), "one_xcc": {}, "two_xccs": {}}
        for name, values in allowed.items()
    }
    for line in lines:
        name, apart, value, count = line.split()
        cases[name][("one_xcc", "two_xccs")[int(apart)]][value] = int(count)
    outside = {
        name: [
            value
            for counts in (case["one_xcc"], case["two_xccs"])
            for value in counts
            if int(value) not in case["allowed"]
        ]
        for name, case in cases.items()
    }
    report = {
        "utc": datetime.now(timezone.utc).isoformat(), "host": platform.node(), "target_id": device, "pairs": PAIRS, "rounds": ROUNDS,
        "runs": RUNS, "cases": cases,
    }  # fmt: skip
    arguments.output.write_text(json.dumps(report, indent=2) + "\n")
    for name, case in cases.items():
        print(name, case["allowed"], case["one_xcc"], case["two_xccs"])
    failed = {name: values for name, values in outside.items() if values}
    print("outside the model:", failed or "none")
    raise SystemExit(bool(failed))


if __name__ == "__main__":
    main()
