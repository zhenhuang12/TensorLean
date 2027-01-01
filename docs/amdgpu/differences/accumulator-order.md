# gfx950 的 16 位累加区的元素顺序

状态由 `python3 scripts/lint/differences.py` 显示。涉及 12 个 Goal，AMD 侧按本页陈述的证明尚未开始，只针对下表列出的实现。

gfx950 上定长且 `Lk ≤ 256` 的反向使用 `a16` 汇编对象，它把 dQ 以自己的次序放进累加区，再由 `fmha_bwd_hd128_dq_shuffle` 排好。请你审批的是存放位置：主 kernel 的 dQ 命题按下面的对应关系陈述。Lean 定义是 [AccumulatorOrder.lean](../../../specs/AMDGPU/Shared/AccumulatorOrder.lean) 的 `AccumulatorHolds`。

对应关系是 16 行 × 128 列的块内的一一对应，`accumulatorElement_cell` 和 `accumulatorCell_element` 已证明两个方向互逆，所以没有元素丢失或重复。累加区的值是另一项差异，见 [backward-accumulator.md](backward-accumulator.md)。

## PTX 要求

- FA2 的累加区以 `kBlockM` 行为一块，块内也有自己的次序，行由 `dqAccumRow`（[42](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L42)）、列由 `dqAccumCol`（[48](../../../specs/CUDA/flash_attention_2/src/csrc/flash_attn/src/flash_bwd_launch_template.lean#L48)）给出，`flash_bwd_convert_dq_kernel` 按同一次序读取。
- FA3 的累加区同样分块存放，块内次序是主 kernel 与转换 kernel 之间的约定（[84–88](../../../specs/CUDA/flash_attention_3/src/hopper/flash_bwd_kernel_sm90.lean#L84)）。

所以两边都有块内次序，差别在于具体的对应关系、块的行数和元素类型。

## AMD 的实际行为

选择条件在 [gfx950 2794–2801](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2794-L2801)，分派在 [gfx950 2866–2867](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/aiter/ops/mha.py#L2866-L2867)，转换对象的选择在 [gfx950 336](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L336)。累加区的大小和步长在 [gfx950 581–592](https://github.com/ROCm/aiter/blob/581579ab51ca26ddd4a08a6aa6aa983a78aaf276/csrc/cpp_itfs/mha_bwd.cu#L581-L592)。

设 dQ 元素在块内的位置为行 `i`、列 `d`，`l = d / 2`。它在累加区同一块的：

- 行 `2 * (l / 8) + l % 2`
- 列 `32 * (l / 2 % 4) + 2 * i + d % 2`

这是从采集对象 `f1493028` 的反汇编得到的。该对象有 146 条指令，每个 wave 处理 16 行，用 4 条 `buffer_load_dwordx4` 读入，再用 16 条 `buffer_store_dword` 按行写出，没有算术运算，也不改变数值。用脚本逐条执行其中计算地址的指令，4 个 wave 的 4096 个字都符合上面的公式，并且各读一次。

主 kernel `56fd78b2`（非因果）和 `df0c12ca`（因果）各有 36 条 `buffer_atomic_pk_add_bf16`，把两个相邻元素作为一个字累加。地址以 64 个 lane 连续的字组成半块的一行，与 `dq_shuffle` 的读法一致（由反汇编和下面的实测得出，没有证明）。

- 每次累加都按 bf16 舍入。PTX 以 fp32 累加，转换时才舍入一次。误差能否满足 PTX 的容差要由证明回答。

## 实测

设备为 MI355X（gfx950），`256 × 256`，参考为 float64。比较的是 `dq_shuffle` 之后的 dQ。次序若不一致，误差会与 dQ 本身同量级。

| 内容 | 相对误差 | 最大绝对误差 |
| --- | --- | --- |
| 非因果，`56fd78b2` 与 `f1493028` | 2.4e-3 | 3.0e-3 |
| 因果，`df0c12ca` 与 `f1493028` | 2.5e-3 | 8.5e-3 |
| 行数不是 16 的倍数，或 `Lk < 256` | 没有实测 | |
| 累加区本身 | 没有单独比较过 | |

数据见 [capture-paths.md](../evidence/capture-paths.md) 的 `asm-bwd` 和 `asm-bwd-causal`。

## 各 Goal 的范围

| 范围 | Goal | 定义 |
| --- | --- | --- |
| `fa2-backward` | `cc284c516e`、`sm100_007c00fefd`、`sm100_f1c1de48c8`、`sm90_2547bedbce`、`sm100_5be3ae0a6d`、`sm100_c537daee20`、`sm90_1eb1a555e6`、`sm90_4c8bf76e69` | `AccumulatorHolds` |
| `fa3-backward` | `a432c8a67d`、`b2656a37e7`、`sm90_54aefe98c6`、`sm90_56970d1c5e` | `AccumulatorHolds` |

只涉及 gfx950。gfx942 没有 `a16` 对象。

## 实现名

范围只适用于下列 kernel 的证书。名字是证书目录中的 `<提供方>/<kernel>`，还没有证书的实现用官方符号名，gfx942 的汇编对象名含 `rtna`。

| 范围 | kernel |
| --- | --- |
| `fa2-backward` | `AITER/fmha_bwd_hd128_bf16_a16_psskddv` |
| `fa3-backward` | `AITER/fmha_bwd_hd128_bf16_a16_psskddv`、`AITER/fmha_bwd_hd128_bf16_causal_br_a16_psskddv` |
