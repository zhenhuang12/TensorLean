# 首批两份 `_bwd_preprocess` 证书

涉及 FlashAttention-2 `flash_bwd_dot_do_o_kernel` 的 4 个 Goal：`d091f5de45`、`sm90_0fe11858d3`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`。每个架构拟登记 1 份代码对象。登记后这 4 行在两个架构上仍未完成。

| 架构 | 代码对象 | 配置 (`PRE_BLOCK`, `waves_per_eu`, `num_stages`, `num_warps`) | 拟登记 / 共需 |
| --- | --- | --- | --- |
| gfx950 | `9367e91f00` | (64, 2, 2, 8)、(64, 2, 1, 8) | 1 / 232 |
| gfx942 | `bcc995a557` | (64, 2, 2, 8) | 1 / 464 |

## 已证明

这 4 个 Goal 对应 `Clear_dQaccum = false`、`p_dropout = 1`。输入 O 和 dO 为 BF16，结果 Delta 为连续存放的 FP32。

范围是 AITER 选中该对象的启动：头维度 128，只有定长输入，序列长度 `L > 1`，O 和 dO 的 batch、头、query 六个步长非负且都被 16 整除，头维度方向步长为 1，batch 和头数从 1 到 65535。grid 为 `(⌈L/64⌉, B, H)`，每个 workgroup 有 8 个 wave、512 个 work-item。Delta 不超过 `2^31 - 1` 字节，所以 `B·H·L` 不超过 536870911。`L` 不必被 16 整除。另须满足下一节各页列出的启动条件。PTX 的前提由手写的 `PtxConditions` 表示，与 PTX 规格由人工核对。`Launch.pre_iff` 证明命题中的 `Launch.Pre` 恰好由 PTX 的前提、`bwd-preprocess-launch`、地址上界、步长宽度和「参数按 ABI 传入」组成，代码对象和存储上限由命题另外写出。在这个范围内，六条声明都已证明：

- 不同 wave 没有数据竞争，`lds-same-value` 所述的 LDS 写入除外。每次启动的全部执行都在有限步内结束。
- 每个未完成的全局写入按至多 4 字节分块，每块都落在某个有效的 Delta 元素内。这些元素以外的全局内存保持初值。dQ 累加区不传给 kernel，它与有效的 Delta 元素不相交时也保持初值。
- 派发结束后，每个有效的 Delta 元素等于 `Σ dO * O` 按某个次序求值的结果。对上表每个配置各存在一组次序，它只随行号变化，该配置的所有启动和两种固件共用。某一行的 O 和 dO 都有限且绝对值不超过 6 时，该行的误差满足 PTX 证书的界。命题约束的是结束时的值，不能推出每个元素必有一次写入，也不能推出只有一个写入者。

命题对上表每个配置和两种固件分别成立，并各给出一个满足前提的启动，用来说明命题不空。它是 `B = H = 1`、`L = 2` 的启动，没有在设备上运行。设备样本为 `L = 128`、2 个头，两个架构的最大绝对误差都是 4.8e-7。

PTX 的 `not_writes_land_issue3162` 用一个变长启动证明越界写入：`B = 1`、`H = 2`、`total_q = 2147483520`，实际只有一行，溢出来自 Delta 带填充的跨度。这两份对象不接受变长输入和这样大的存储，所以没有重现该反例，也没有证明 AMD 在更大的启动上正确。

## 差异

十类差异都适用于两个架构和 4 个 Goal。摘要随页面内容变化，由 `python3 scripts/lint/differences.py <类>` 重新得到。

| 类别 | 内容 | 当前摘要 |
| --- | --- | --- |
| [address-space](address-space.md) | 三块存储的结束地址都不超过 `2^48` | `1200f06a1e5aaffa0ce88c0348b7fcb45daae1c5efa1c96eadc56f79d5d67ecb` |
| [bwd-preprocess-launch](bwd-preprocess-launch.md) | grid 非空，Delta 指针被 16 整除，Delta 存储恰好分配，并与输入和参数区分离 | `2d14c4884c5d0558ac449b524acd6589f994897d49e026871035d4ec2d31b932` |
| [bwd-preprocess-objects](bwd-preprocess-objects.md) | 一行由多份代码对象承接，哪次启动选中哪份以编译实测为依据 | `e2ede4ad2271072eba16bfed11a3d7dca645af2e813d048e45a0a343bb91c00f` |
| [bwd-preprocess-storage](bwd-preprocess-storage.md) | O、dO、Delta 的存储各不超过 `2^31 - 1` 字节 | `1cfd9947515b41846317cf3e49ad52fad4479d197cf59c5407f3e93fd71d5aa7` |
| [bwd-preprocess-strides](bwd-preprocess-strides.md) | 步长和长度参数都在 32 位有符号范围内 | `b7f6f0e40fb7837bdf9ec96147d18769f9b71e88a25c2080e43369e4e33f878c` |
| [execution-form](execution-form.md) | 竞争、终止和内存保护对从启动可达的状态陈述。读取来源、唯一写入者和同一 wave 内的 lane 没有单独的结论 | `b5ac4845e79fe27e5918a2f3a99159fca43c9d13ff364c5bab0ea9971393c895` |
| [layout](layout.md) | Delta 按 AMD 的布局存放，行数不取整到 128 的倍数 | `f806b80fb43406d9438467b403e8d548742e3caa89455c271af778c6b4295a22` |
| [lds-same-value](lds-same-value.md) | 允许同一工作组的两个 wave 同时向同一 LDS 地址写同一个数 | `3c53a361cda257f545abf31eafc2236eace651a5ab74b9c9343fe5774e7f781c` |
| [ptx-defects](ptx-defects.md) | PTX 证明存在越界写入。这里证明范围内没有越界写入 | `f493f0dfdc5db5f665bb36d8bb28cdaf34a0a17b841c5a3b30109faf170c9d7a` |
| [result-form](result-form.md) | 约束派发结束后的值，求和次序不同，NaN 的位不限 | `d6a8a2854e7b5402aabd97db123a3db74c8d816e5c98eb420e06f8e0fd8f7c32` |

## 由你决定

- 是否批准上面每一类差异。批准按类记录，写法见 [差异审批](../verification.md#差异审批)。
- 全部批准后，这 4 行仍是 `review`，直到每个架构的全部代码对象都登记。
- 不批准的类别，对应的 4 行保持未完成。
