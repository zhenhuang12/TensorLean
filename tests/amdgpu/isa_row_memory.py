"""The rows of `isa_rows.py` that a whole wave executes with memory: bulk and tensor copies, reductions, `ldmatrix`,
`stmatrix`, `mma.sync`, `wgmma`, moves of an accumulator, the mbarrier, `bar.warp.sync` and the extents of a launch.

Each workgroup has one wave, 4096 bytes of global memory and 4096 bytes of LDS, all with random contents. A lane has
operands in `v40` to `v55`, results in `v56` to `v63` and a result predicate. The expected registers and both memories
are computed here from the PTX rules. Transfers of several lanes take effect in the order of the lanes.
"""

import struct

from isa_row_values import decode, decode_ocp, order, rounded

PREFIX = "wave_"
LANES, WORDS, RESULTS, SIZE = 64, 17, 9, 4096
OLD = 0xDEADBEEF
GRID, GROUP = (8, 2, 2), (8, 4, 2)
BLOCKS = GRID[0] * GRID[1] * GRID[2]
NO_ADDRESS = ("mma", "wgmma", "tile", "extent", "cluster")
MASK32, MASK64 = 2**32 - 1, 2**64 - 1


def kernel(name, code, lines):
    set_up = "; ".join(
        [f"v_mov_b32 v{40 + k}, %{k}" for k in range(WORDS)]
        + [f"v_mov_b32 v{56 + k}, {OLD:#x}" for k in range(8)]
        + ["v_mov_b32 v39, %16", "s_mov_b64 s[30:31], -1", "s_mov_b64 s[26:27], exec", "s_mov_b64 s[40:41], %18",
           "s_mov_b32 s42, %19", "s_mov_b32 s43, %20", "s_mov_b32 s44, %21",
           "v_cmp_ne_u32 s[28:29], 0, v39", "s_nop 4", "s_mov_b64 exec, s[28:29]", "s_nop 15"]
    )  # fmt: skip
    finish = (
        "s_nop 15; s_mov_b64 exec, s[26:27]; s_nop 15; s_waitcnt vmcnt(0) lgkmcnt(0); "
        "v_cndmask_b32 v39, 0, 1, s[30:31]; global_store_dwordx4 %17, v[56:59], off; "
        "global_store_dwordx4 %17, v[60:63], off offset:16; global_store_dword %17, v39, off offset:32; "
        "s_waitcnt vmcnt(0)"
    )
    inputs = ", ".join(f'"v"(r[{k}])' for k in range(WORDS))
    clobbers = ", ".join(
        [f'"v{k}"' for k in range(39, 170)]
        + [f'"s{k}"' for k in range(26, 100)]
        + ['"vcc"', '"scc"', '"memory"']
    )
    row = name.removeprefix(PREFIX)
    pairs, shared = ([], []) if row.startswith(NO_ADDRESS) else ([0], [2])
    if row == "warp_sync":
        pairs, shared = [0, 6], [2, 5]
    addresses = "".join(
        f"""  {{ const uint64_t place = reinterpret_cast<uint64_t>(memory) + r[{k}];
    r[{k}] = static_cast<uint32_t>(place); r[{k + 1}] = static_cast<uint32_t>(place >> 32); }}
"""
        for k in pairs
    ) + "".join(f"  r[{k}] += base;\n" for k in shared)
    return f"""__global__ void {name}(const uint32_t* in, uint32_t* out, uint8_t* memory) {{
  alignas(16) __shared__ uint8_t shared[{SIZE}];
  const uint32_t lane = threadIdx.x + {GROUP[0]} * (threadIdx.y + {GROUP[1]} * threadIdx.z);
  const uint32_t block = blockIdx.x + {GRID[0]} * (blockIdx.y + {GRID[1]} * blockIdx.z);
  uint32_t r[{WORDS}];
  for (uint32_t k = 0; k < {WORDS}; ++k) r[k] = in[{WORDS} * ({LANES} * block + lane) + k];
  out += {RESULTS} * ({LANES} * block + lane);
  memory += {2 * SIZE} * block;
  for (uint32_t k = lane; k < {SIZE}; k += {LANES}) shared[k] = memory[{SIZE} + k];
  __syncthreads();
  const uint32_t base = static_cast<uint32_t>(reinterpret_cast<uint64_t>(&shared[0]));
{addresses}  asm volatile(
{lines(f"{set_up}; {code}; {finish}")}
    :: {inputs}, "v"(out), "s"(__builtin_amdgcn_implicitarg_ptr()),
       "s"(blockIdx.x), "s"(blockIdx.y), "s"(blockIdx.z) : {clobbers});
  __syncthreads();
  for (uint32_t k = lane; k < {SIZE}; k += {LANES}) memory[{SIZE} + k] = shared[k];
}}
"""


def host(names):
    launches = "\n".join(
        f'    if (name == "{name}") {name}<<<dim3({", ".join(map(str, GRID))}), dim3({", ".join(map(str, GROUP))})>>>(in, out, source);'
        for name in names
    )
    return f"""  if (name.rfind("{PREFIX}", 0) == 0) {{
    const size_t given = {4 * BLOCKS * LANES * WORDS}, taken = {4 * BLOCKS * LANES * RESULTS}, bytes = {2 * BLOCKS * SIZE};
    std::vector<uint8_t> words(given + bytes), results(taken + bytes);
    FILE* file = std::fopen(arguments[2], "rb");
    if (!file || std::fread(words.data(), 1, words.size(), file) != words.size()) return 1;
    std::fclose(file);
    CHECK(hipMalloc(&in, given)); CHECK(hipMalloc(&out, taken)); CHECK(hipMalloc(&source, bytes));
    CHECK(hipMemcpy(in, words.data(), given, hipMemcpyHostToDevice));
    CHECK(hipMemcpy(source, words.data() + given, bytes, hipMemcpyHostToDevice));
{launches}
    CHECK(hipGetLastError());
    CHECK(hipMemcpy(results.data(), out, taken, hipMemcpyDeviceToHost));
    CHECK(hipMemcpy(results.data() + taken, source, bytes, hipMemcpyDeviceToHost));
    file = std::fopen(arguments[3], "wb");
    if (!file || std::fwrite(results.data(), 1, results.size(), file) != results.size()) return 1;
    std::fclose(file);
    return 0;
  }}
"""


def signed(value, bits):
    return value - 2**bits if value >> (bits - 1) else value


def reduced(operation, bits, old, value):
    if operation == "fadd":
        total = sum(
            order(decode("f64", code))[1] for code in (old, value)
        )  # Finite operands.
        return ("sum", rounded("f64", ("number", total < 0, abs(total))))
    mask = 2**bits - 1
    choose = min if operation.endswith("min") else max
    return {
        "add": lambda: (old + value) & mask, "inc": lambda: 0 if old >= value else old + 1,
        "dec": lambda: value if old == 0 or old > value else old - 1,
        "and": lambda: old & value, "or": lambda: old | value, "xor": lambda: old ^ value,
        "umin": lambda: min(old, value), "umax": lambda: max(old, value),
        "smin": lambda: choose(old, value, key=lambda x: signed(x, bits)),
        "smax": lambda: choose(old, value, key=lambda x: signed(x, bits)),
    }[operation]()  # fmt: skip


def read(memory, place, size):
    return int.from_bytes(memory[place : place + size], "little")


def write(memory, place, size, value):
    memory[place : place + size] = value.to_bytes(size, "little")


def expected_transfer(name, words, outside, shared):
    """One lane's transfer, on both memories."""
    kind, form = name.split("_", 1)
    start, place = words[0], words[2]
    if kind == "bulk":
        for k in range(min(words[3], 12)):
            if form == "load":
                shared[place + k] = outside[start + k]
            else:
                outside[start + k] = shared[place + k]
    elif kind == "tensor":
        stride = words[7] | words[8] << 32
        for k in range(12):
            x, y = (signed(words[3], 32) + k // 2 % 3, signed(words[4], 32) + k // 6)
            inside = 0 <= x < words[5] and 0 <= y < words[6]
            far = start + 2 * x + stride * y + k % 2
            near = place + (k ^ 8)
            if form == "load":
                shared[near] = outside[far] if inside else 0
            elif inside:
                outside[far] = shared[near]
    else:
        operation, bits = form.split("_")
        size = int(bits) // 8
        for k in range(min(words[3], 3)):
            value = read(shared, place + size * k, size)
            old = read(outside, start + size * k, size)
            result = reduced(operation, int(bits), old, value)
            if isinstance(result, tuple):
                result = encode(result[1])
            write(outside, start + size * k, size, result)


def encode(value):
    number = float(value[2]) if value[0] == "number" else float("inf")
    return struct.unpack("<Q", struct.pack("<d", -number if value[1] else number))[0]


def matrix_half(name, addresses, lane, matrix, half):
    """The address of a 16-bit item, by the tables of `ldmatrix` and `stmatrix` in the PTX ISA."""
    row, column = lane // 4, 2 * (lane % 4) + half
    if name.endswith("trans"):
        row, column = column, row
    return addresses[8 * matrix + row] + 2 * column


def item(kind, words, index):
    """Item `index` of a factor as a number."""
    if kind == "f32":
        return value_of("f32", words[index])
    return value_of(kind, words[index // 2] >> 16 * (index % 2) & 0xFFFF)


def value_of(kind, code):
    return order(decode(kind, code))[1]


def product_layout(shape, lane):
    """The rows and columns of the items of A and B in a lane, by the PTX ISA."""
    row, column = lane // 4, lane % 4
    if shape == "k16":
        a = [
            (row + 8 * (k // 2 % 2), 2 * column + k % 2 + 8 * (k // 4))
            for k in range(8)
        ]
        b = [(2 * column + k % 2 + 8 * (k // 2), row) for k in range(4)]
    elif shape == "k8":
        a = [(row + 8 * (k // 2), 2 * column + k % 2) for k in range(4)]
        b = [(2 * column + k, row) for k in range(2)]
    else:
        a = [(row + 8 * (k % 2), column + 4 * (k // 2)) for k in range(4)]
        b = [(column + 4 * k, row) for k in range(2)]
    return a, b


def check_product(name, lanes, results):
    _, shape, kind, *half = name.split("_")
    wrong = []
    for warp in range(2):
        left, right, start = {}, {}, {}
        members = lanes[32 * warp : 32 * warp + 32]
        for lane, words in enumerate(members):
            a, b = product_layout(shape, lane)
            left.update({place: item(kind, words[0:4], k) for k, place in enumerate(a)})
            right.update(
                {place: item(kind, words[4:6], k) for k, place in enumerate(b)}
            )
            for k in range(4):
                place = (lane // 4 + 8 * (k // 2), 2 * (lane % 4) + k % 2)
                start[place] = item("f16" if half else "f32", words[6:10], k)
        depth = 16 if shape == "k16" else 8
        for lane, words in enumerate(members):
            found = results[32 * warp + lane]
            size = 2 if half else 4
            good = found[size:8] == [OLD] * (8 - size)
            if not words[16]:
                good = found == [OLD] * 8 + [1]
            for k in range(4 if words[16] else 0):
                row, column = lane // 4 + 8 * (k // 2), 2 * (lane % 4) + k % 2
                total = start[row, column] + sum(
                    left[row, d] * right[d, column] for d in range(depth)
                )
                good = good and item("f16" if half else "f32", found, k) == total
            if not good:
                wrong.append((32 * warp + lane, found))
    return wrong


# Element types of `wgmma`. TF32 elements are FP32 words.
GROUP_BYTES = {"f16": 2, "bf16": 2, "tf32": 4, "e4m3": 1, "e5m2": 1, "s8": 1, "u8": 1}


def group_number(kind, code):
    if kind in ("s8", "u8"):
        return signed(code, 8) if kind == "s8" else code
    if kind in ("e4m3", "e5m2"):
        return order(decode_ocp(kind, code))[1]
    return value_of("f32" if kind == "tf32" else kind, code)


def group_address(low, high, k_major, size, mn, k):
    """The address of an element, by the layouts and the swizzle of matrix descriptors in the PTX ISA."""
    start, leading, stride = ((word & 0x3FFF) << 4 for word in (low, low >> 16, high))
    mode = high >> 30
    line = (16, 128, 64, 32)[mode]
    along, across = (k * size, mn) if k_major else (mn * size, k)
    if mode == 0:
        group, next_line = (stride, leading) if k_major else (leading, stride)
        offset = across % 8 * 16 + across // 8 * group + along // 16 * next_line + along % 16  # fmt: skip
    elif k_major:
        offset = across % 8 * line + across // 8 * stride + along
    else:
        offset = across % 8 * line + across // 8 * stride + along // line * leading + along % line  # fmt: skip
    address = start + offset
    return address ^ (address >> 7 & (0, 7, 3, 1)[mode]) << 4


def group_row(name):
    """Types of the factors, options, columns of the first factor and the first accumulator that is stored."""
    _, a, b, *options = name.split("_")
    return a, b, options, 32 // GROUP_BYTES[a], 4 if "n24" in options else 0


def check_group_product(name, lanes, results, shared):
    """`wgmma` in the threads of one wave, by the PTX figures for the accumulators and for a first factor in registers."""
    a, b, options, depth, first = group_row(name)
    upper = 64 if "upper" in options else 0
    registers = "regs" in options
    first_words = lanes[next(k for k in range(LANES) if lanes[k][16])]
    second = first_words[4:6] if registers else first_words[2:4]

    def left(row, k):
        size = GROUP_BYTES[a]
        if registers:
            half, parts = depth // 2, 4 // size
            thread = 32 * (row // 16) + 4 * (row % 8) + k % half // parts
            word = lanes[thread - upper][2 * (k // half) + row % 16 // 8]
            code = word >> 8 * size * (k % half % parts) & 2 ** (8 * size) - 1
        else:
            code = read(shared, group_address(*first_words[:2], "trans" not in options, size, row, k), size)  # fmt: skip
        return group_number(a, code) * (-1 if "nega" in options else 1)

    def right(column, k):
        size = GROUP_BYTES[b]
        k_major = "trans" not in options and "transb" not in options
        place = group_address(*second, k_major, size, column, k)
        return group_number(b, read(shared, place, size)) * (-1 if "negb" in options else 1)  # fmt: skip

    wrong = []
    for lane, words in enumerate(lanes):
        expected = [OLD] * 8
        found = results[lane]
        for register in range(8 if words[16] else 0):
            item, thread = first + register, upper + lane
            row = 16 * (thread // 32) + thread % 32 // 4 + 8 * (item // 2 % 2)
            column = 8 * (item // 4) + 2 * (thread % 4) + item % 2
            total = sum(left(row, k) * right(column, k) for k in range(depth))
            start = words[8 + register]
            if a in ("s8", "u8"):
                expected[register] = (start * bool(words[6]) + total) % 2**32
            else:
                total += value_of("f32", start) if words[6] else 0
                # Every sum is exact in binary32. The sign of a zero is open.
                same = value_of("f32", found[register]) == total
                expected[register] = found[register] if same else small("f32", float(total))  # fmt: skip
        if found != [*expected, 1]:
            wrong.append((lane, found, expected))
    return wrong


def group_operands(name, block, lanes, memory, generator):
    """Operands of `wgmma`, with elements that keep the sums exact. Odd blocks have denormal FP8 elements."""
    a, b, options, depth, first = group_row(name)
    tiny = a in ("e4m3", "e5m2") and block % 2
    exact = []
    if tiny:
        exact = [sign | code for sign in (0, 128) for code in range(8)]
    elif a in ("e4m3", "e5m2"):
        for code in range(256):
            values = [decode_ocp(kind, code) for kind in (a, b)]
            if all(value[0] == "number" and value[2] <= 16 and value[2] * 16 % 1 == 0 for value in values):  # fmt: skip
                exact.append(code)

    def element():
        if a in ("s8", "u8"):
            return generator.getrandbits(8)
        if exact:
            return generator.choice(exact)
        return small("f32" if a == "tf32" else a, generator.randrange(-60, 61))

    size = GROUP_BYTES[a]
    for place in range(0, 2 * SIZE, size):
        write(memory, place, size, element())

    def descriptor(k_major, item_size, places):
        """Random offsets for which all elements are in the memory."""
        while True:
            most = generator.choice((8, 32, 128, 256))
            low = generator.randrange(128) | generator.randrange(most) << 16
            high = generator.randrange(most) | block // 2 % 4 << 30
            end = max(group_address(low, high, k_major, item_size, mn, k) for mn in places for k in range(depth))  # fmt: skip
            if end + item_size <= SIZE:
                return low, high

    upper = 32 if "upper" in options else 0
    k_major = "trans" not in options and "transb" not in options
    second = descriptor(k_major, GROUP_BYTES[b], range(2 * (first + 8)))
    shared = [0] * 8
    if "regs" in options:
        shared[4:6] = second
    else:
        shared[0:2] = descriptor("trans" not in options, size, range(upper, upper + 32))
        shared[2:4] = second
    # The last bit of a product of denormals has this exponent.
    unit = sum({"e4m3": -9, "e5m2": -16}[kind] for kind in (a, b)) if tiny else -2
    shared[6] = generator.choice((0, 1, 2**31))
    for words in lanes:
        words[:8] = shared
        if "regs" in options:
            for register in range(4):
                codes = b"".join(element().to_bytes(size, "little") for _ in range(4 // size))  # fmt: skip
                words[register] = read(codes, 0, 4)
        for register in range(8, 16):
            if a not in ("s8", "u8"):
                number = generator.randrange(-5000, 5001)
                words[register] = small("f32", number * 2.0**unit)


def check_mbarrier(name, lanes, results, before, after):
    """The word holds the parity of the phase and the arrivals so far."""
    wrong = []
    active = [lane for lane in range(LANES) if lanes[lane][16]]
    first = lanes[active[0]]
    expected = bytearray(before)
    if name == "mbarrier_init":
        for lane in active:
            write(expected, lanes[lane][2], 4, 0)
        wrong += [(k, r) for k, r in enumerate(results) if r != [OLD] * 8 + [1]]
    elif name == "mbarrier_arrive":
        limit = first[3]
        old = read(before, first[2], 4)
        turns = {(old + k) % (limit + 1) for k in range(len(active))}
        write(expected, first[2], 4, (old + len(active)) % (limit + 1))
        got = [results[lane][0] for lane in active]
        if len(active) <= limit and (set(got) != turns or len(got) != len(turns)):
            wrong.append((0, "turns", sorted(got)))
        elif not set(got) <= turns:
            wrong.append((0, "states", sorted(got)))
        for lane in range(LANES):
            own = results[lane]
            if own[1:] != [OLD] * 7 + [1] or (lane not in active and own[0] != OLD):
                wrong.append((lane, own))
    else:
        phase = read(before, first[2], 4) >= first[4]
        for lane, own in enumerate(results):
            holds = phase != bool(lanes[lane][5] & 1)
            good = own[2:8] == [OLD] * 6
            good = good and own[8] == (holds if lane in active else 1)
            if not good:
                wrong.append((lane, own))
    if expected != after:
        wrong.append((0, "memory"))
    return wrong


def swapped(name, words, old):
    """The word after the operation of a lane on the word `old`."""
    operation, type_ = name.split("_")[2:]
    if type_ == "f32":
        total = order(decode("f32", old))[1] + order(decode("f32", words[4]))[1]
        return small("f32", float(rounded_number("f32", total)))
    bits = 16 if type_ in ("f16", "bf16") else int(type_[1:])
    mask, shift = 2**bits - 1, words[3]
    a, b, c = old >> shift & mask, words[4] & mask, words[5] & mask
    if operation == "fadd":
        total = value_of(type_, a) + value_of(type_, b)
        new = small(type_, float(rounded_number(type_, total)))
    elif operation in ("exch", "cas"):
        new = b if operation == "exch" else c if a == b else a
    else:
        choice = {"min": "smin", "max": "smax"} if type_[0] == "s" else {"min": "umin", "max": "umax"}  # fmt: skip
        new = reduced(choice.get(operation, operation), bits, a, b)
    return old & ~(mask << shift) | new << shift


def rounded_number(kind, exact):
    value = rounded(kind, ("number", exact < 0, abs(exact)))
    return -value[2] if value[1] else value[2]


def in_turns(name, start, final, waiting):
    """Whether lanes with the words `(operands, seen)` can change the word one after the other from `start` to `final`."""
    reached = {(start, frozenset(range(len(waiting))))}
    for _ in waiting:
        following = set()
        for current, left in reached:
            for index in left:
                words, seen = waiting[index]
                if seen == current:
                    following.add((swapped(name, words, current), left - {index}))
        reached = following
    return any(current == final for current, _ in reached)


def check_swap(name, lanes, results, before, after):
    start = 0 if "global" in name else SIZE
    field = 0 if start == 0 else 2
    wrong = [
        (lane, own)
        for lane, own in enumerate(results)
        if own[1:] != [OLD] * 7 + [1] or (not lanes[lane][16] and own[0] != OLD)
    ]
    expected = bytearray(before)
    for place in {words[field] for words in lanes if words[16]}:
        waiting = [
            (words, own[0])
            for words, own in zip(lanes, results, strict=True)
            if words[16] and words[field] == place
        ]
        old, new = (read(memory, start + place, 4) for memory in (before, after))
        write(expected, start + place, 4, new)
        if not in_turns(name, old, new, waiting):
            wrong.append(("order", place, old, new))
    if expected != after:
        wrong.append(("memory", "outside"))
    return wrong


def check(name, block, lanes, results, before, after):
    """`before` and `after` are the global bytes and the LDS bytes of a workgroup."""
    outside, shared = bytearray(before[:SIZE]), bytearray(before[SIZE:])
    if name.startswith("mma"):
        wrong = check_product(name, lanes, results)
    elif name.startswith("wgmma"):
        wrong = check_group_product(name, lanes, results, shared)
    elif name.startswith("mbarrier"):
        wrong = check_mbarrier(name, lanes, results, before[SIZE:], after[SIZE:])
        shared = bytearray(after[SIZE:])
    elif name.startswith("swap"):
        wrong = check_swap(name, lanes, results, before, after)
        outside, shared = bytearray(after[:SIZE]), bytearray(after[SIZE:])
    else:
        wrong = []
        expected = [[OLD] * 8 for _ in range(LANES)]
        for lane, words in enumerate(lanes):
            if name.startswith("tile"):
                # Lane `lane` has the columns `8 * (lane // 32)` to `+ 7` of row `lane % 32`. Element (r, c) of a
                # tile is in register `r % 4` of lane `c + 16 * (r // 4)`.
                for k in range(8):
                    row, column = lane % 32, 8 * (lane // 32) + k
                    holder = (4 * (row // 16) + row % 4, column + 16 * (row % 16 // 4))
                    if name == "tile_store":
                        expected[holder[1]][holder[0]] = words[k]
                    elif words[16]:
                        expected[lane][k] = lanes[holder[1]][holder[0]]
            elif not words[16]:
                continue
            elif name.startswith(("bulk", "tensor", "reduce")):
                expected_transfer(name, words, outside, shared)
            elif name.startswith(("ldmatrix", "stmatrix")):
                warp = 32 * (lane // 32)
                addresses = [lanes[warp + k][2] for k in range(32)]
                for matrix in range(int(name.split("_")[1][1:])):
                    places = [
                        matrix_half(name, addresses, lane - warp, matrix, half)
                        for half in (0, 1)
                    ]
                    if name.startswith("ld"):
                        low, high = (read(shared, place, 2) for place in places)
                        expected[lane][matrix] = low | high << 16
                    else:
                        for half, place in enumerate(places):
                            value = words[3 + matrix] >> 16 * half & 0xFFFF
                            write(shared, place, 2, value)
            elif name == "extent":
                expected[lane][:6] = [*GRID, *GROUP]
            elif name.startswith("cluster"):
                found = cluster_registers(name, block)
                expected[lane][: len(found)] = found
        if name == "warp_sync":
            for words in lanes:
                if words[16]:
                    write(outside, words[0], 4, words[3])
                    write(shared, words[2], 4, words[4])
            for lane, words in enumerate(lanes):
                if words[16]:
                    expected[lane][:2] = [
                        read(outside, words[6], 4),
                        read(shared, words[5], 4),
                    ]
        wrong = [
            (lane, results[lane], expected[lane])
            for lane in range(LANES)
            if results[lane] != [*expected[lane], 1]
        ]
    memory = bytes(outside + shared)
    if memory != after:
        place = next(k for k in range(2 * SIZE) if memory[k] != after[k])
        wrong.append(("memory", place, memory[place], after[place]))
    return [(block, *mistake) for mistake in wrong]


def cluster_registers(name, block):
    """The PTX values for clusters of `size` workgroups, in the workgroup with the number `block`."""
    _, form, extent = name.split("_")
    size = [int(count) for count in extent.split("x")]
    place = [block % GRID[0], block // GRID[0] % GRID[1], block // (GRID[0] * GRID[1])]
    inner = [position % count for position, count in zip(place, size, strict=True)]
    return {
        "rank": [inner[0] + size[0] * (inner[1] + size[1] * inner[2]), size[0] * size[1] * size[2]],
        "inner": inner, "extent": size,
        "cluster": [position // count for position, count in zip(place, size, strict=True)],
        "count": [whole // count for whole, count in zip(GRID, size, strict=True)],
    }[form]  # fmt: skip


def small(kind, value):
    if kind == "f32":
        return struct.unpack("<I", struct.pack("<f", value))[0]
    if kind == "f16":
        return struct.unpack("<H", struct.pack("<e", value))[0]
    return small("f32", value) >> 16


def random_block(name, block, generator):
    lanes = [[generator.getrandbits(32) for _ in range(WORDS)] for _ in range(LANES)]
    memory = bytearray(generator.randbytes(2 * SIZE))
    chance = (1.0, 0.7, 0.1)[block % 3]
    for words in lanes:
        words[16] = int(generator.random() < chance)
    lanes[generator.randrange(LANES)][16] = 1
    kind = name.split("_")[0]
    if name.endswith("half"):  # PTX needs all lanes of a warp.
        for words in lanes:
            words[16] = 1
    crowded = block % 2
    slots = generator.sample(range(LANES), LANES)
    for lane, words in enumerate(lanes):
        slot = generator.randrange(4) if crowded else slots[lane]
        if kind == "bulk":
            words[0] = generator.randrange(SIZE - 12) if crowded else 64 * slot + generator.randrange(50)  # fmt: skip
            words[2] = generator.randrange(SIZE - 12)
            words[3] = generator.randrange(13)
        elif kind == "tensor":
            words[5], words[6] = generator.randrange(1, 9), generator.randrange(1, 5)
            words[3] = generator.randrange(-4, 10) % 2**32
            words[4] = generator.randrange(-3, 6) % 2**32
            words[7], words[8] = 16 + 2 * generator.randrange(8), 0
            words[0] = 2 * generator.randrange((SIZE - 160) // 2)
            words[2] = 16 * generator.randrange(SIZE // 16)
        elif kind == "reduce":
            size = int(name.rpartition("_")[2]) // 8
            words[0] = size * (generator.randrange(8) if crowded else 4 * slot)
            words[2] = size * generator.randrange(SIZE // size - 3)
            words[3] = generator.randrange(4)
        elif kind == "swap":
            type_ = name.rpartition("_")[2]
            bits = 32 if type_ == "f32" else 16 if type_.endswith("16") else 8
            words[0] = words[2] = 4 * (generator.randrange(12) if crowded else slot)
            words[3] = bits * generator.randrange(32 // bits)
            if type_.endswith("8") and generator.randrange(2):
                words[4] = generator.randrange(4)
            if "fadd" in name:
                words[4] = small(type_, generator.randrange(-4096, 4096) / 64)
        elif kind in ("ldmatrix", "stmatrix"):
            words[2] = 16 * (generator.randrange(8) if crowded else slot)
        elif kind == "mma":
            factor = name.split("_")[2]
            for k in range(6):
                if factor == "f32":
                    words[k] = small("f32", generator.randrange(-60, 61))
                else:
                    low, high = (small(factor, generator.randrange(-9, 10)) for _ in range(2))  # fmt: skip
                    words[k] = low | high << 16
            for k in range(6, 10):
                if name.endswith("half"):
                    low, high = (small("f16", generator.randrange(-300, 301)) for _ in range(2))  # fmt: skip
                    words[k] = low | high << 16
                else:
                    words[k] = small("f32", generator.randrange(-5000, 5001) / 4)
        elif name == "warp_sync":
            words[0], words[2] = 4 * slots[lane], 4 * slots[-lane]
            words[6], words[5] = (4 * generator.randrange(LANES) for _ in range(2))
        elif name == "mbarrier_init":
            words[2], words[3] = 8 * slots[lane], 0
    if kind == "wgmma":
        group_operands(name, block, lanes, memory, generator)
    if kind == "mbarrier" and name != "mbarrier_init":
        expected = generator.choice((1, 2, 5, 64, 100, 2**20 - 1))
        place = 8 * generator.randrange(SIZE // 8)
        word = generator.randrange(2 * expected)
        write(memory, SIZE + place, 4, word)
        for words in lanes:
            words[2] = place
            words[3] = 2 * expected - 1 if name.endswith("arrive") else 0
            words[4] = expected
    if name.startswith("swap") and "fadd" in name:
        type_ = name.rpartition("_")[2]
        size = 4 if type_ == "f32" else 2
        for place in range(0, 2 * SIZE, size):
            write(memory, place, size, small(type_, generator.randrange(-(2**11), 2**11) / 16))  # fmt: skip
    if name.startswith("swap") and name.endswith("8"):
        for place in range(2 * SIZE):
            memory[place] = memory[place] % 4 if generator.randrange(2) else memory[place]  # fmt: skip
    if name == "reduce_fadd_64":
        for place in range(0, 2 * SIZE, 8):
            value = generator.randrange(-(2**53), 2**53) * 2.0 ** generator.randrange(-60, -40)  # fmt: skip
            memory[place : place + 8] = struct.pack("<d", value)
    return lanes, memory


def run(name, generator, execute):
    """`execute` takes the operands and the memory as bytes and returns the results and the memory."""
    blocks = [random_block(name, block, generator) for block in range(BLOCKS)]
    words = [word for lanes, _ in blocks for lane in lanes for word in lane]
    data = execute(
        struct.pack(f"<{len(words)}I", *words) + b"".join(memory for _, memory in blocks)
    )  # fmt: skip
    taken = 4 * BLOCKS * LANES * RESULTS
    results = [list(row) for row in struct.iter_unpack(f"<{RESULTS}I", data[:taken])]
    wrong, compared = [], 0
    for block, (lanes, memory) in enumerate(blocks):
        after = data[taken + 2 * SIZE * block : taken + 2 * SIZE * (block + 1)]
        mine = results[LANES * block : LANES * (block + 1)]
        compared += sum(words[16] for words in lanes)
        wrong += check(name, block, lanes, mine, bytes(memory), after)
    return {"compared": compared, "failure_count": len(wrong), "first": wrong[:3]}
