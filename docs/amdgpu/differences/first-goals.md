# 首批两份 `_bwd_preprocess` 证书

涉及 FlashAttention-2 `flash_bwd_dot_do_o_kernel` 的 4 个 Goal：`d091f5de45`、`sm90_0fe11858d3`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`。每个架构登记 1 份代码对象，这 4 行在两个架构上都还没有完成。

| 架构 | 代码对象 | 配置 (`PRE_BLOCK`, `waves_per_eu`, `num_stages`, `num_warps`) | 已登记 / 共需 |
| --- | --- | --- | --- |
| gfx950 | `9367e91f00` | (64, 2, 2, 8)、(64, 2, 1, 8) | 1 / 232 |
| gfx942 | `bcc995a557` | (64, 2, 2, 8) | 1 / 464 |

## 已证明

范围是 AITER 选中该对象的启动：头维度 128，只有定长输入，序列长度 `L > 1`，O 和 dO 的六个步长都被 16 整除，batch 和头数小于 65536。`L` 不必被 16 整除。另须满足下一节各页列出的启动条件。`Launch.pre_iff` 证明命题中的 `Launch.Pre` 恰好由 PTX 的前提、`bwd-preprocess-launch`、地址上界、步长宽度和「参数按 ABI 传入」组成，代码对象和存储上限由命题另外写出。在这个范围内，六条声明都已证明：

- 不同 wave 没有数据竞争，`lds-same-value` 所述的 LDS 写入除外。每次启动的全部执行都在有限步内结束。
- 每次对全局内存的写入都落在 Delta 的有效元素内。这些元素以外的全局内存保持初值。dQ 累加区不传给 kernel，它与有效的 Delta 元素不相交时也保持初值。
- 派发结束后，每个有效的 Delta 元素等于 `Σ dO * O` 按某个次序求值的结果。对上表每个配置各存在一组次序，它只随行号变化，该配置的所有启动和两种固件共用。输入绝对值不超过 6 时，误差满足 PTX 证书的界。

命题对上表每个配置和两种固件分别成立，并各给出一个满足前提的启动，用来说明命题不空。它是 `B = H = 1`、`L = 2` 的启动，没有在设备上运行。设备样本为 `L = 128`、2 个头，两个架构的最大绝对误差都是 4.8e-7。

PTX 的 `not_writes_land_issue3162` 用一个变长启动证明越界写入：`B = 1`、`H = 2`、`total_q = 2147483520`，实际只有一行，溢出来自 Delta 带填充的跨度。这两份对象不接受变长输入和这样大的存储，所以没有重现该反例，也没有证明 AMD 在更大的启动上正确。

## 差异

十类差异都适用于两个架构和 4 个 Goal。摘要随页面内容变化，由 `python3 scripts/lint/differences.py <类>` 重新得到。

| 类别 | 内容 | 当前摘要 |
| --- | --- | --- |
| [address-space](address-space.md) | 三块存储的结束地址都不超过 `2^48` | `1200f06a1e5aaffa0ce88c0348b7fcb45daae1c5efa1c96eadc56f79d5d67ecb` |
| [bwd-preprocess-launch](bwd-preprocess-launch.md) | grid 非空，Delta 指针被 16 整除，Delta 存储恰好分配，并与输入和参数区分离 | `452c4c238a70924284ac6ef694d775c90b67560d464cba0d7258175788303f50` |
| [bwd-preprocess-objects](bwd-preprocess-objects.md) | 一行由多份代码对象承接，哪次启动选中哪份以编译实测为依据 | `52b6511e025600141cdfc4f68e172e050c769188c412719d1ab52a02f23073f3` |
| [bwd-preprocess-storage](bwd-preprocess-storage.md) | O、dO、Delta 的存储各不超过 `2^31 - 1` 字节 | `5f0589ce6a6c8bd0316d3372e53bbdf3e7f7706120165d8064c69db6d77f3119` |
| [bwd-preprocess-strides](bwd-preprocess-strides.md) | 步长和长度参数都在 32 位有符号范围内 | `232e9576664f5b25b9d00ba791f808597fb7d67a893b09e9d2f3a30613775889` |
| [execution-form](execution-form.md) | 竞争、终止和内存保护对从启动可达的状态陈述。读取来源、唯一写入者和同一 wave 内的 lane 没有单独的结论 | `2606b492f3d9f97fe092800b76b13b9050d941ea69c473dc2f407adaef9acb26` |
| [layout](layout.md) | Delta 按 AMD 的布局存放，行数不取整到 128 的倍数 | `f806b80fb43406d9438467b403e8d548742e3caa89455c271af778c6b4295a22` |
| [lds-same-value](lds-same-value.md) | 允许同一工作组的两个 wave 同时向同一 LDS 地址写同一个数 | `5316a6d872158a443dbdbe1dd3801664663d4ad0e6d2f82a567983e3b1ad25f3` |
| [ptx-defects](ptx-defects.md) | PTX 证明存在越界写入。这里证明范围内没有越界写入 | `849fe44957658e9b8622cc727c5d12aab3b7b319f21774e27e40f62e2a13cafc` |
| [result-form](result-form.md) | 约束派发结束后的值，求和次序不同，NaN 的位不限 | `681e2df54e7865420855b6930bc02eb1bd33ade1eed51fb31918c5982d39d244` |

## 由你决定

- 是否批准上面每一类差异。批准按类记录，写法见 [差异审批](../verification.md#差异审批)。
- 全部批准后，这 4 行仍是 `review`，直到每个架构的全部代码对象都登记。
- 不批准的类别，对应的 4 行保持未完成。
