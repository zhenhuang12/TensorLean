# 证书 Goal 与 PTX 命题的逐项对照

证书仓 `work-certs` 分支有 707 个 AMD `Goal.lean`，没有一个的命题与 PTX 命题相同。全部差异待用户决定，相关清单行不得记为 `pass`。

[certificate-statements.tsv](certificate-statements.tsv) 每行对应一个 Goal、汇总、终止证明或反证模块，列出对应的 PTX Goal、差异编号和定义域。编号的含义如下。对照由阅读两侧的定理陈述得出，没有在 Lean 中证明两侧的强弱关系。

所有 AMD 命题都以 AMD 的机器模型、代码对象和启动状态陈述，程序按描述符的模式解码。这一点不单列编号。

## `_bwd_preprocess`：696 个 Goal

对应 `flash_bwd_dot_do_o_kernel` 的 `d091f5de45`、`sm90_0fe11858d3`、`sm100_2f93d3fb32`、`sm100_f64cc1f00b`。

| 编号 | 条款 | PTX | AMD |
| --- | --- | --- | --- |
| P1 | 存储大小 | 不限 | `Out`、`DO`、`Delta` 各不超过 `2^31 - 1` 字节。更大的存储上有反证，终止性除外 |
| P2 | 启动范围 | 一个 Goal 覆盖整个定义域 | 一个 Goal 只覆盖选中该代码对象的启动，整数参数在 32 位内。六个声明陈述 `uses` 中的第一组，`serves` 陈述全部各组。`served_on` 证明各对象合起来覆盖 P1 范围内步长都在 32 位的全部启动。步长超出 32 位的启动没有证书，见 [合成清单中的一行](bwd-preprocess-variants.md#合成清单中的一行) |
| P3 | `not_writes_land_issue3162` | 证明存在越界写入 | 在 P1 范围内证明相反的结论 `WritesLand` |
| P4 | `final_values` | 值是 PTX 程序的求和式。两个 Goal 另有前提 `SafeFromIssue3162` | 值是某个固定求和次序的舍入结果，次序随代码对象而定，NaN 的位不限 |
| P5 | `write_fits` | 每次写出的误差 | 终态每个 `Delta` 元素的误差。包含与 PTX 相同的界，另有一条按乘积绝对值之和给出的界 |
| P6 | 数据竞争 | `TrackedDRF` | wave 之间只允许向同一 LDS 地址写入同一个 binary32 数。不适用于 `9367e91f`、`bcc995a5` 的 Goal，它们证明无竞争 |
| P7 | 定义域的写法 | 布局与输入范围 | 只适用于 `9367e91f`、`bcc995a5` 的 Goal。它们不按 AITER 的调用陈述，直接在代码对象的参数上写条件，见下 |

`9367e91f`（gfx950）和 `bcc995a5`（gfx942）的 Goal 以 `BwdPreprocess.Pre` 为前提。除 P1、P2 外，条件如下：

- 指针 4 字节对齐且小于 `2^48`。PTX 的布局已要求 16 字节对齐，对齐一项不缩小范围。
- `64 * grid.x ≤ 2^31`，行下标非负，输入的行下标为偶数。后者来自步长被 16 整除的编译条件，属于 P2。
- 有效行的 `Delta` 下标互不相同，写入区与读取区不重叠。PTX 布局规定各张量不重叠，按该布局放置的 `Delta` 满足这两项。这是推断，没有在 Lean 中证明。
- 头维度固定为 128。
- P1 对这两个 Goal 的准确说法是，每个有效行位于指针起 `2^31` 字节内。

PTX 的 `sgrid_frame_and_footprint` 另有前提 `B * H * seqlen_q_rounded < 2^31`，AMD 在 P1 范围内不需要它。

## `attn_fwd`：9 个 Goal

| 编号 | 条款 | PTX | AMD |
| --- | --- | --- | --- |
| F1 | 头数、长度、头维度 | 任意 | 每个对象固定，只有 batch 任意。数值见 TSV |
| F2 | 布局 | 只受布局约束 | 行内连续，stride 非负，指针和编译时标记的 stride 被 16 整除，每块存储小于 2 GiB，地址小于 `2^48` |
| F3 | 设备前提 | `write_fits` 对符合 ISA 和 TensorCore 模型的设备陈述 | `verified` 以 `Approximate`、`AlignedDot` 为前提，gfx950 另加 `BlockTranspose` |
| F4 | `write_fits` | 每次写出的误差 | 终态 `O` 与 LSE 的误差。容差取 PTX 规格原文 |
| F5 | `not_writes_land_issue3162` | 证明存在越界写入 | 在 F1、F2 范围内证明相反的结论 `WritesLand`，每个可达状态的每次写入都落在 `O` 或 LSE 的元素内 |
| F6 | 变长与其他选项 | 8 个 Goal 接受变长 | 只有定长，没有窗口、ALiBi 和 softcap |
| F7 | 没有 key 的行 | LSE 为 `+∞` | 反证，变长对象写 `0` |
| F8 | 结果 | LSE 为 `+∞` | `stores_zero`、`not_verified`。每次合法启动都有 128 行写成 `0`。没有证明 `O` 和其余行的 LSE |
| F9 | 比例 | `scale_softmax` 是输入 | 编译时固定为 `11863283 / 134217728`，即 fp32 的 `128^(-1/2)`，见 [forward-fixed-shape.md](../differences/forward-fixed-shape.md) |

`AttnFwdGoal` 的命题以代码字、描述符、参数位置、wave 数和 LDS 大小为参数。访问范围和内存保护（`FrameAndFootprint`）在每个可达状态成立，并对缓存写回可能留下的每份内存（`Machine.Leaves`）陈述，与 PTX 的 `sgrid_frame_and_footprint` 一致，不再是差异。`final_values` 的结果也对写回后的每份内存陈述。无竞争由 `DataRaceFree` 陈述，不允许任何竞争。`verified` 自身不排除 LDS 同值写入。

`b211300add`、`sm100_7e0b7a03f1`、`sm100_ee82cff400`、`sm90_865a5c6c44` 要求长度为块大小的倍数，只有 128 × 128 的 `89051081`、`6a31b9f9` 对应它们。`77bda050` 只作附加证书，不登记。

因果对象 `30535f6b`、`69a85111`、`77bda050` 没有对应的公开 PTX Goal，这些公开 Goal 都没有因果掩码。上表对它们比较的是同一个 PTX 规格 `flash_fwd_kernel_spec`。

### 整体受 `Served` 限制的证书

`forward-lse` 的差异只涉及没有可见 key 的行的 LSE（`RowServed`），其余结论须对每次启动成立。没有任何 `attn_fwd` 定理以 `Split.Served` 为显式前提。限制来自 F1 固定的长度。

| 证书 | 状态 |
| --- | --- |
| gfx950 `89051081`、`5cb9d681`、`8bc8dd85`，gfx942 `6a31b9f9`、`74faf337`、`09bbc1c2`、`77bda050` | 所有定理只覆盖每个 query 都有可见 key 的启动，即整体受限。数据竞争、终止、访问、frame、`O` 也不例外 |
| gfx950 `30535f6b`，gfx942 `69a85111` | 启动中总有看不到 key 的行。数据竞争、故障、终止、frame 对该对象的全部启动成立。`O` 与其余行的 LSE 未证明 |
| gfx950 `a13f07de`，gfx942 `eb2e8087` | 变长对象，只有一次启动的反证。没有对每次启动成立的定理 |

`verified` 等定理之外，可登记的 6 个对象还按 PTX 实例逐条陈述 `AttnFwdGoal` 的命题，范围相同。

其他 kernel 也有名为 `Served` 的范围，含义不同，与 `forward-lse` 无关。它们同样限制整个证书：

- `_bwd_preprocess` 的 696 个 Goal，范围是 P1。例外是 6 个 `Termination` 模块，它们对任意存储大小成立。
- `fmha_bwd_hd128_dq_convert_bf16` 的 Goal，范围是 `DqConvert.Served`，见 C2、C3。
- `bwd_kernel_fused_noncausal` 的 Goal，范围见 B1 至 B7。

## `bwd_kernel_fused_noncausal`：1 个 Goal

对应 `flash_bwd_dq_dk_dv_loop_seqk_parallel_kernel` 的 8 个 Goal。

| 编号 | 条款 | PTX | AMD |
| --- | --- | --- | --- |
| B1 | 头数 | 任意 `Hk`、`G` | 查询头和 KV 头都是 2 |
| B2 | 长度形式 | 4 个 Goal 接受变长 | 定长 |
| B3 | 长度 | 0 至 131072 | 两个长度都被 16 整除 |
| B4 | stride | 任意 | 非负且被 16 整除 |
| B5 | 指针 | 只受布局约束 | 16 字节对齐，地址小于 `2^48` |
| B6 | 存储 | 不限 | 每块小于 2 GiB |
| B7 | 累加份数 | `deterministic` 时可有多份 | 一份 |
| B8 | `dQ` 输出 | 写 fp32 累加区，比例由另一个 kernel 相乘 | 直接写 bf16 的 `DQ`，已乘比例 |
| B9 | `dK`、`dV` | 按查询头输出 | 按 KV 头求和。这里每个 KV 头只有一个查询头，结果相同 |
| B10 | `write_fits` | 每次写出的误差，`dQ` 比较除去比例的 `dq_accum` | 终态的误差，`dQ` 比较已乘比例的 `DQ`。数字同为 7% 加 `1e-5`，但换算到 `dq_accum` 的尺度后绝对项是 `1e-5 / scale`。比例不超过 1，所以 AMD 的绝对项不比 PTX 严，相对项不变。`dK`、`dV` 没有这个差别 |
| B11 | `Lk = 0` | grid 为 0（`BugDisproof`） | 仍然启动，`DQ` 为 0 |
| B12 | `not_read_events_land_issue3162` | 存在越界读取 LSE 的启动，反例为 `H = 32768` | 在 B1 至 B6 范围内证明相反的结论 `ReadsLand`，每次读取都落在参数区或某个张量的元素内。该头数由其他对象处理 |
| B13 | 概率上限 | 数值证明中的 `assumedFloatRanges` | 规格中的前提，概率不超过 `1025 / 1024` |
| B14 | 设备前提 | ISA 和 TensorCore 模型 | `Approximate`、`AlignedDot`、`BlockTranspose` |
| B15 | 数据竞争 | 6 个 Goal 为 `shared_drf`，2 个为 `drf_holds` | wave 之间允许向同一 LDS 地址写入同一个值 |
| B16 | 头维度 | 规格允许的各值 | 固定为 128 |
| B17 | 可选功能 | 窗口、ALiBi、softcap | 没有窗口、ALiBi、softcap 和 dropout |

`BwdNoncausalGoal` 的访问范围和内存保护在每个可达状态成立，也对写回后的每份内存陈述，与 PTX 一致。`sm90_1eb1a555e6`、`sm90_4c8bf76e69` 的 `drf_holds` 排除一切竞争，AMD 的 `SharedDataRaceFree` 比它弱，即 B15。

## `dq_convert`：1 个 Goal

对应 `flash_bwd_convert_dq_kernel` 的 4 个 Goal。

| 编号 | 条款 | PTX | AMD |
| --- | --- | --- | --- |
| C1 | 结果 | `dQ = Σ accum * c` | 只转换一次，没有比例参数。比例由梯度 kernel 相乘，该步骤未证明 |
| C2 | 分片与长度 | 可有多个分片，可变长 | 一个分片，定长，且 AITER 选中该对象（`decision` 为 `dqConvert`） |
| C3 | 地址 | 只受布局约束 | 每行的偏移都没有回绕，行之间不重叠，地址小于 `2^48`。序列步长达到 `2^32` 字节时有反证 |
| C4 | `final_values` 的舍入 | PTX 的舍入 | binary32 非规格化数先变为零。依据是 gfx950 实测 |
| C5 | `write_fits` | 规格容差 | 一次 BF16 舍入，绝对项 `2^-126`，输入须在 BF16 范围内。与规格容差的关系见 [dq-convert.md](dq-convert.md) |
| C6 | 同步 | 无竞争 | 仅 gfx942，反证。对象使用尚未写回的寄存器 |
| C7 | `all_structural` | 视图形式、输出位置、读取落点、唯一写者、元素写全和写入落点 | 只陈述写入落在 dQ 的某一行内。输出位置、唯一写者和元素写全由 `final_values` 与 `drf_holds` 间接给出，没有单独陈述。已列入 [unwritten.json](../differences/unwritten.json)，还没有差异页 |

`final_values` 的命题是 `FinalValuesFlushed`，即用该架构清零后的转换实例化的 `FinalValues`。
