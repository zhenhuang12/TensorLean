# 差异总表

AMD 的证明与 PTX 的 Goal 有 28 类差异，另有 5 类只涉及指令行和 `lean` 行，每类一行，都由你决定是否批准。细节、官方源码和实测在各页。实际批准状态由 `python3 scripts/lint/differences.py` 显示。

- 一个 Goal 通常涉及多类差异，它的全部差异都获批、证明也完成后才能登记。只批准一类不能完成任何 Goal。
- 批准只针对该页列出的架构、Goal 和 kernel。不批准的差异，对应的 Goal 保持未完成，或改用别的官方路线。
- 「Goal 数」是该类涉及的 PTX Goal，两个架构合计只算一次。各类之间有重复，不能相加。
- 「首批」表示已有证书的 kernel 用到它，即 AITER Triton 的前向、Delta、反向和 gfx950 的 `dq_convert`。其余各类只用于汇编和 CK 路线，那些证明尚未开始。

## 排除一部分输入

| 类别 | Goal 数 | 架构 | 首批 | 差异 | 主要风险 | 是否批准 |
| --- | --- | --- | --- | --- | --- | --- |
| [address-space](address-space.md) | 104 | 两者 | 是 | 只覆盖缓冲区地址低于 `2^48` 的启动 | 地址更高时会访问错误的位置。推断 PyTorch 在这两种设备上不会分配这样的地址，没有查证驱动 | 由你决定 |
| [offsets](offsets.md) | 54 | 两者 |  | 只覆盖偏移不超过 32 位等界限的启动 | 更大的张量在 PTX 规格内，AMD kernel 会读写错误的地址，官方入口不一定报错 | 由你决定 |
| [parameters](parameters.md) | 26 | 两者 |  | 排除 AMD kernel 不能表达的参数，包括部分变长输入、头维度、页表和逐头 descale | gfx950 的 FP8 kernel 只读第一个 descale，传入不同的值时不报错，结果用错缩放。这一点由反汇编得出，没有实测 | 由你决定 |
| [official-route](official-route.md) | 31 | 两者 |  | 汇编证书只覆盖公开入口会选中汇编的启动 | 短 query 等启动实际由 CK 完成，不另证 CK 就没有证书 | 由你决定 |
| [combine](combine.md) | 50 | 两者 |  | 合并 kernel 排除交换布局、分片数不同、`Dv > 256`、偏移达到 `2^31` 等输入 | 涉及 50 个 Goal，证明尚未开始，批准后仍可能证不出来 | 由你决定 |
| [forward-fixed-shape](forward-fixed-shape.md) | 12 | 两者 | 是 | 前向证书只覆盖三组固定的头数和长度 | 只是 PTX 定义域中很小的一部分。实际使用的多数形状没有证书。汇编路线可以覆盖任意长度，尚未证明 | 由你决定 |
| [backward-fixed-shape](backward-fixed-shape.md) | 8 | 两者 | 是 | 反向证书只覆盖 2 个查询头、2 个 KV 头，长度须被 16 整除 | 其他头数，包括全部 GQA 和 MQA，没有证书。gfx942 在这个范围内也还没有证书 | 由你决定 |
| [bwd-preprocess-strides](bwd-preprocess-strides.md) | 4 | 两者 | 是 | Delta 证书只覆盖步长和长度参数在 32 位有符号范围内的启动 | 超出范围的启动没有证书 | 由你决定 |
| [bwd-preprocess-storage](bwd-preprocess-storage.md) | 4 | 两者 | 是 | Delta 证书只覆盖 O、dO、Delta 的存储都不超过 `2^31 - 1` 字节的启动 | 更大的存储在 PTX 规格内，AMD 在其中一部分启动上读写错误的地址，不报错 | 由你决定 |
| [bwd-preprocess-launch](bwd-preprocess-launch.md) | 4 | 两者 | 是 | Delta 证书另要求 grid 非空、Delta 指针被 16 整除、Delta 恰好分配并与输入分离 | 自行分配 Delta、且分配更大或与输入重叠的调用方没有证书。官方宿主的默认分配满足这些条件 | 由你决定 |
| [dq-convert-range](dq-convert-range.md) | 4 | gfx950 | 是 | dQ 转换证书只覆盖定长、由 AITER 分派给它且偏移不回绕的启动 | 变长、`Lq ≤ 16`、`Lk ≤ 256`、确定性的启动没有证书 | 由你决定 |

## 改变命题或数据的对应方式

| 类别 | Goal 数 | 架构 | 首批 | 差异 | 主要风险 | 是否批准 |
| --- | --- | --- | --- | --- | --- | --- |
| [forward-lse](forward-lse.md) | 12 | 两者 | 是 | 没有可见 key 的行，接受 AMD 写出的 LSE 与 PTX 不同 | 读取这些行的 LSE 的下游代码会得到不同的值。其余行和 O 不受影响 | 由你决定 |
| [forward-splits](forward-splits.md) | 8 | 两者 |  | 分片边界由 CK 决定，只覆盖至多 8 片，单分片改为约束两个 kernel 之后的结果 | 单个分片的 O 和 LSE 与 PTX 不能逐片对照。9 至 128 片没有证书 | 由你决定 |
| [layout](layout.md) | 49 | 两者 | 是 | 前向 LSE 排除两种输出布局。反向的 Delta 和累加区用 AMD 自己的布局 | 直接读取这些中间量，或使用被排除布局的调用方，不能按 PTX 的约定使用 | 由你决定 |
| [dq-scale](dq-scale.md) | 12 | 两者 | 是 | `c` 在梯度 kernel 中先乘，dQ 容差换了比较对象 | `c < 1` 时，梯度一步的绝对误差项为 `1e-5 / c`，比 PTX 宽 | 由你决定 |
| [backward-accumulator](backward-accumulator.md) | 16 | 两者 |  | dQ 命题约束全部分片之和，不约束每个分片 | 单个分片的错误若在求和时抵消，命题看不出来。多分片在汇编路线上被排除 | 由你决定 |
| [accumulator-order](accumulator-order.md) | 12 | gfx950 |  | `a16` 对象按自己的次序存放 dQ 累加区，再由 `dq_shuffle` 排好 | 主 kernel 的结果须与 `dq_shuffle` 一起使用，单独读取会得到错位的元素 | 由你决定 |
| [backward-host-steps](backward-host-steps.md) | 10 | 两者 |  | 累加区清零，以及 dK、dV 按 KV 头求和，由宿主的 PyTorch 运算完成 | 这两步只作为前提，没有代码对象，也没有证明 | 由你决定 |
| [backward-natural-log](backward-natural-log.md) | 10 | 两者 |  | FA3 反向主 kernel 直接读自然对数 LSE 和一个比例 | PTX 另外写出的以 2 为底的 LSE 和信号量没有对应输出。两个比例各自独立的启动被排除 | 由你决定 |
| [keyless-rows](keyless-rows.md) | 8 | 两者 |  | 没有可见 key 的行，输入的 LSE 是 `-∞`，命题按 0 代入 | gfx950 没有实测。`a32` 与 `a16` 的处理方式不同，证明要分别完成 | 由你决定 |
| [fp8-format](fp8-format.md) | 1 | gfx942 |  | gfx942 按 `e4m3fnuz` 解释同一字节，descale 各乘 2 | 含 `0x80`、`0x7f`、`0xff` 的输入被排除。调用方若不加倍 descale，结果会错 | 由你决定 |
| [lds-same-value](lds-same-value.md) | 12 | 两者 | 是 | 允许同一工作组的两个 wave 同时向同一 LDS 地址写同一个数 | 它比「没有数据竞争」弱，依赖硬件对同值写入不产生其他结果 | 由你决定 |
| [execution-form](execution-form.md) | 28 | 两者 | 是 | 竞争、终止和内存保护对「从启动可达的状态」陈述，不对同步计划、事件图和任意 CTA 子集陈述 | 读取来源、唯一写入者和同一 wave 内的 lane 没有单独的结论 | 由你决定 |
| [result-form](result-form.md) | 28 | 两者 | 是 | 数值命题约束派发结束后的值，不约束每次写出的值 | 中途写出的错误值若随后被覆盖，命题看不出来 | 由你决定 |
| [ptx-defects](ptx-defects.md) | 24 | 两者 | 是 | PTX 的「存在出错的启动」改为 AMD 在受限启动上访问在界内 | 两边覆盖不同的启动，不能说明 AMD 修复了这些缺陷。更大的启动在 AMD 上也可能越界 | 由你决定 |

## 增加前提

| 类别 | Goal 数 | 架构 | 首批 | 差异 | 主要风险 | 是否批准 |
| --- | --- | --- | --- | --- | --- | --- |
| [device-premises](device-premises.md) | 20 | 两者 | 是 | 误差界以三条关于设备的命题为前提：近似指令、舍入模型、转置载入 | 这三条由手册和实测支持，没有证明。设备若不符合，误差界不成立 | 由你决定 |
| [probability-range](probability-range.md) | 8 | 两者 | 是 | 反向误差界以每个概率不超过 `1025 / 1024` 为前提 | 输入的 LSE 与 Q、K 不匹配时前提不成立，误差界不适用 | 由你决定 |
| [bwd-preprocess-objects](bwd-preprocess-objects.md) | 4 | 两者 | 是 | 「哪次启动选中哪份 Delta 代码」以编译器的实测为依据 | 换编译器版本后对应关系可能改变。首批两份证书各只覆盖一个版本，4 个 Goal 共需 232 份（gfx950）和 464 份（gfx942） | 由你决定 |

## 指令行和 `lean` 行

这些差异不涉及任何官方 kernel，范围按 `coverage.tsv` 的行登记。

| 类别 | 行数 | 架构 | 行 | 差异 | 主要风险 | 是否批准 |
| --- | --- | --- | --- | --- | --- | --- |
| [exact-values](exact-values.md) | 16 | 两者 | 12 个浮点指令行和 4 个整数指令行，见该页 | 格式不能表示的结果，PTX 保留精确值，AMD 存舍入后的数 | 比较和取整的结果可能与 PTX 不同，由此改变程序的分支 | 由你决定 |
| [barrier-shared-wave](barrier-shared-wave.md) | 1 | 两者 | `bar` | 513 至 1024 个线程的 CTA 中，同一 wave 的两个 warp 须一起等待 | 一个 warp 等待时另一个须先继续的程序可能不结束 | 由你决定 |
| [barrier-late-wait](barrier-late-wait.md) | 1 | 两者 | `bar` | 带线程数的形式，等待的 wave 不得落后一个计数周期 | 落后整个周期时该 wave 继续等待，不会提前离开 | 由你决定 |
| [expect-after-copy](expect-after-copy.md) | 1 | 两者 | `cpAsyncArrive` | 排除拷贝先完成、后 `expect_tx` 且相位已不缺任何到达时发出的指令 | PTX 的相位在此结束，AMD 的字不变，等待该相位的线程可能不再继续 | 由你决定 |
| [pipeline-waves](pipeline-waves.md) | 3 | 两者 | `FwdPipe2D`、`MqaPipeModel`、`Mqa2LoopModel` | 流水线按 wave 和计数器陈述，没有 PTX 线程动作表的逐项对应 | 拷贝与生产者异步完成的程序不在范围内 | 由你决定 |

## 还没有成文的差异

下列条目在 [unwritten.json](unwritten.json) 中，没有可供批准的页面。它们涉及的 kernel 在条目清除前不能登记。

| 条目 | Goal 数 | 架构 | 内容 |
| --- | --- | --- | --- |
| `dq-convert-structure` | 4 | gfx950 | PTX 的 `all_structural` 中，AMD 只陈述了写入落在 dQ 的一行内 |
| `dq-convert-gfx942-wait` | 4 | gfx942 | gfx942 的 `dq_convert` 缺少一条 `s_waitcnt`，证书是反证 |
| `device-premises-asm-ck` | 104 | 两者 | 汇编和 CK 路线的设备前提 |
| `result-form-asm-ck` | 104 | 两者 | 汇编和 CK 路线的数值、竞争、终止和内存保护命题的写法 |
| `ptx-defects-asm-ck` | 50 | 两者 | PTX 已知缺陷在汇编和 CK 路线上的对应结论 |
| `bug-rows` | 11 | 两者 | PTX 反例行应证的方向，须先由你决定，见 [bug-rows.md](bug-rows.md) |
| `ck-delta-range` | 10 | 两者 | CK 首个反向 kernel 的偏移、布局和头维度范围 |
| `ck-backward-range` | 12 | 两者 | CK 反向主 kernel 用于推荐汇编的 Goal 时的范围 |
| `asm-deterministic-range` | 4 | 两者 | 汇编反向主 kernel 用于确定性 Goal 时的范围 |
| `asm-forward-dim-range` | 4 | 两者 | 汇编前向用于任意头维度的 Goal 时的范围 |
| `ck-forward-range` | 8 | 两者 | CK 前向用于头维度 128 的 Goal 时的范围 |
| `fp8-rounding` | 1 | 两者 | FP8 前向把概率量化后能否满足 PTX 的容差 |

`bug-rows` 中有 3 行的结论取决于选哪条官方路线，建议先看该页的「请你决定」。
