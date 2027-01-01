# 浮点结果在 PTX 中保留精确值，在 AMD 上按格式舍入

状态由 `python3 scripts/lint/differences.py` 显示。只涉及下表的指令行，两个架构相同，不涉及官方 kernel 的 Goal。

请你审批的是以下范围。格式能表示的结果，两边是同一个数。格式不能表示的结果，AMD 寄存器存舍入后的数，PTX 寄存器存精确值。

## PTX 要求

PTX 语义的浮点寄存器存一个精确数，并标明它的格式。指令不舍入，后续指令以相同格式读它时也得到精确值（[Float.lean](../../../lean/PtxSem/Semantics/Float.lean)）。实际硬件的舍入误差由单独的误差分析给出。

格式没有对应编码的精确数，仍可供部分整数指令读取。`setp`、`bfe`、`shr` 和 `and` 按精确数的符号和指数给出结果（[ThreadStep.lean](../../../lean/PtxSem/Semantics/ThreadStep.lean) 的 `floatCodeCmp`、`signExpBits`）。

## AMD 的实际行为

AMD 寄存器只有编码。一条指令的精确结果按目的格式舍入到最近值，同样近时取偶数，超过最大值时为无穷。`cvtToF8x2` 先限制到最大有限值，再舍入。

`redux`、`wgmma` 和 `mmaSync` 含多次加法。`redux` 每次相加后舍入。`wgmma` 的结果与精确值之差不超过命题给出的误差界。`mmaSync` 的命题把点积写成机器的 `deepDot`，没有误差界。

| 范围 | 行 | AMD 的结果 |
| --- | --- | --- |
| `once` | `ffma`、`ffmaMix`、`fbin`、`fmax3`、`fsetp`、`cvt`、`cvtPack`、`cvtFromF8x2`、`cvtToF8x2` | 精确结果舍入一次。`fmax3`、`fsetp` 和 `cvtFromF8x2` 自身不舍入，差异来自读入的操作数 |
| `sums` | `redux`、`wgmma`、`mmaSync` | 多次舍入 |
| `bits` | `setp`、`bfe`、`shr`、`ibin` | 整数指令读浮点寄存器的编码。`ibin` 只涉及用不含尾数位的掩码做 `and` |

`HasCode`（[Line.lean](../../../lean/AMDGPU/Semantics/Line.lean)）是范围的定义。`ExactValueExpected`（[ExactValueSpec.lean](../../../lean/AMDGPU/Lowering/Instr/ExactValueSpec.lean)）证明，舍入后的数等于精确值，当且仅当格式有它的编码。

零的符号也不同。PTX 只有一个 0，按整数读取时为 `+0` 的编码。AMD 的结果可以是 `-0`，编码为 `0x80000000`。按数值比较、相加时两者相同，按整数读取时不同。

## 例子

下列值由 [PtxExact.lean](../../../tests/amdgpu/PtxExact.lean) 逐条证明，分别用 PTX 和 AMD 的语义计算。

| 运算 | PTX | AMD |
| --- | --- | --- |
| `f32` 的 `1 × 1 + 2⁻²⁴` | `1 + 2⁻²⁴` | 1 |
| 上一行的结果与 1 比较大于 | 真 | 假 |
| 上述结果、1、0 的最大值 | `1 + 2⁻²⁴` | 1 |
| 上述结果向上取整为 `u32` | 2 | 1 |
| `17 / 16` 转 `e4m3` 再转 `f16` | `17 / 16` | 1 |
| `9 / 8` 转 `e5m2` 再转 `f16` | `9 / 8` | 1 |
| `f32` 依次计算 `1 + 2⁻²⁴ - 1` | `2⁻²⁴` | 0 |
| `f32` 的 `2⁻¹⁵¹` 按位与 0 比较相等 | 假 | 真 |
| `f32` 的 `2 - 2⁻²⁴` 的指数字段，由 `bfe` 或 `shr` 读取 | 127 | 128 |
| `-1 × 0 + (-0)` 的编码 | `0x00000000` | `0x80000000` |

## 影响

比较和取整的结果可能改变，由此改变程序的分支。单条指令的命题不能排除这种情况。kernel 的误差证明须像 PTX 的误差分析那样计入每次舍入。

这些行的 AMD 命题不以 `HasCode` 为前提，没有编码的精确结果也有结论，即舍入后的值或误差界。
